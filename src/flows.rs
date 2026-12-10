//! What frost-hwi does with devices. Each flow drives frostsnap_core's coordinator and moves its
//! messages to and from the devices; none of the protocol logic lives here.

use crate::devices::{Devices, Event};
use crate::wallet::{Key, Wallet};
use anyhow::{anyhow, bail, ensure, Result};
use frostsnap_comms::{
    CommsMisc, CoordinatorSendBody, CoordinatorSendMessage, Destination, DeviceName,
    DeviceSendBody, NameCommand,
};
use frostsnap_core::{
    bitcoin_transaction::TransactionTemplate,
    coordinator::{
        restoration::{RecoverShare, ToUserRestoration},
        BeginKeygen, CoordinatorSend, CoordinatorToUserKeyGenMessage, CoordinatorToUserMessage,
        CoordinatorToUserSigningMessage,
    },
    device::KeyPurpose,
    message::{
        screen_verify::ScreenVerify, CoordinatorToDeviceMessage, DeviceToCoordinatorMessage,
        EncodedSignature, HeldShare2,
    },
    tweak::{Keychain, NormalIndex},
    DeviceId, RestorationId, SignSessionId, WireSignTask,
};
use miniscript::bitcoin::{Address, Network, Psbt};
use rand_core::RngCore;
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

/// Nonce streams kept per device. The app keeps 4 and a device has at least 8 slots, so with 2
/// neither coordinator pushes the other's streams out.
pub const NONCE_STREAMS: usize = 2;

/// How long the set of connected devices must stay unchanged before we act on it.
const SETTLE: Duration = Duration::from_secs(2);
const TICK: Duration = Duration::from_millis(500);
/// When Core is waiting on us and nothing has happened for this long, give back what we have.
/// A device the user declined on says nothing, so without this Core would wait forever.
const IDLE: Duration = Duration::from_secs(300);
/// How often one run will send a signing request to the same device. A device that restarts
/// instead of answering would otherwise be asked again every time it reconnects.
const MAX_REQUESTS: u32 = 3;

pub trait Ui {
    fn info(&mut self, message: &str);
    fn ask(&mut self, question: &str) -> Result<String>;
}

pub fn keygen(
    wallet: &mut Wallet,
    devices: &mut impl Devices,
    ui: &mut impl Ui,
    threshold: u16,
    key_name: &str,
    network: Network,
    rng: &mut impl RngCore,
) -> Result<Key> {
    ensure!(threshold >= 1, "threshold must be at least 1");
    ui.info("Connect every device that will hold a share of the new key.");
    let connected = settle(devices)?;
    wallet.note_names(&connected)?;
    let n = connected.len();
    for id in connected.keys() {
        ui.info(&format!("  {}", wallet.device_label(*id)));
    }
    ensure!(
        n >= threshold as usize,
        "{n} devices connected but the threshold is {threshold}"
    );
    let answer = ui.ask(&format!(
        "Create a {threshold}-of-{n} key named '{key_name}' with these devices? [y/N] "
    ))?;
    ensure!(answer.trim().eq_ignore_ascii_case("y"), "cancelled");

    for (id, name) in &connected {
        match name {
            // The firmware only saves a device's name when keygen finalizes, from the pending name
            // set by a Naming preview. Send every already-named device its current name so it has
            // one to save; otherwise it panics at finalize with "must have named device before
            // starting keygen" (device/src/esp32_run.rs:615).
            Some(name) => {
                let name = DeviceName::try_from(name.as_str())
                    .map_err(|_| anyhow!("device name is too long"))?;
                devices.send(CoordinatorSendMessage::to(
                    *id,
                    CoordinatorSendBody::Naming(NameCommand::Preview(name)),
                ));
            }
            None => name_device(wallet, devices, ui, *id)?,
        }
    }
    wallet.note_names(&devices.connected())?;

    let devices_in_order: Vec<DeviceId> = connected.keys().copied().collect();
    let begin = wallet.coordinator.begin_keygen(
        BeginKeygen::new(
            devices_in_order.clone(),
            threshold,
            key_name.to_string(),
            KeyPurpose::Bitcoin(network),
            rng,
        ),
        rng,
    )?;
    let keygen_id = begin.0.keygen_id;
    send_all(devices, begin);

    let access_structure_ref = 'keygen: loop {
        match devices.next_event(TICK)? {
            Some(Event::Changed) => {
                if !all_connected(devices, &devices_in_order) {
                    wallet.coordinator.cancel_keygen(keygen_id);
                    bail!("a device was disconnected during key generation");
                }
            }
            Some(Event::Message {
                from,
                body: DeviceSendBody::Core(message),
            }) => {
                for to_user in recv(wallet, devices, from, message)? {
                    let CoordinatorToUserMessage::KeyGen { inner, .. } = to_user else {
                        continue;
                    };
                    match inner {
                        CoordinatorToUserKeyGenMessage::CheckKeyGen { session_hash } => {
                            let code = &session_hash.0[..4];
                            ui.info(&format!(
                                "Check that every device shows the code {:02x}{:02x} {:02x}{:02x}, then confirm on each one.\n\
                                 Your devices are the check: if any device shows a different code, don't confirm.",
                                code[0], code[1], code[2], code[3]
                            ));
                        }
                        CoordinatorToUserKeyGenMessage::KeyGenAck {
                            all_acks_received: true,
                            ..
                        } => {
                            let finalize = wallet.coordinator.finalize_keygen(
                                keygen_id,
                                wallet.encryption_key,
                                rng,
                            )?;
                            let access_structure_ref = finalize.access_structure_ref;
                            send_all(devices, finalize);
                            break 'keygen access_structure_ref;
                        }
                        CoordinatorToUserKeyGenMessage::KeyGenAck { from, .. } => {
                            ui.info(&format!("{} confirmed", wallet.device_label(from)));
                        }
                        CoordinatorToUserKeyGenMessage::ReceivedShares { .. } => {}
                    }
                }
            }
            _ => {}
        }
    };
    wallet.save()?;
    devices.flush()?;

    let all: BTreeSet<DeviceId> = devices_in_order.into_iter().collect();
    replenish_nonces(wallet, devices, ui, &all, rng)?;
    key_for(wallet, access_structure_ref.key_id)
}

/// How a signing run ended.
#[derive(Debug)]
pub enum Signed {
    /// Every input we own is signed.
    Complete(Psbt),
    /// Some devices still have to sign. The session is saved, so running again with the same
    /// transaction picks up where this left off.
    Partial { have: usize, need: usize },
}

/// Signs `psbt`, resuming a saved session for the same transaction if there is one.
///
/// Devices can sign one at a time, connected in any order: the session lives in the wallet.
/// `interactive` is false when Core is calling. Then nothing is asked, and once no device that
/// still has to sign is connected, it returns [`Signed::Partial`] instead of waiting.
pub fn sign_psbt(
    wallet: &mut Wallet,
    devices: &mut impl Devices,
    ui: &mut impl Ui,
    key: &Key,
    psbt: &Psbt,
    interactive: bool,
    rng: &mut impl RngCore,
) -> Result<Signed> {
    let template = TransactionTemplate::from_psbt(psbt, &[key.master_appkey])
        .map_err(|e| anyhow!("can't sign this PSBT: {e}"))?;
    let scoped = template.as_seen_by(key.master_appkey);
    let n_signatures = scoped.iter_our_inputs().count();
    let task = WireSignTask::BitcoinTransaction(template);

    let existing = wallet.coordinator.active_signing_sessions().find(|s| {
        s.key_id == key.access_structure_ref.key_id && s.init.group_request.sign_task == task
    });
    let session_id = match existing {
        Some(session) => {
            ui.info(&format!(
                "Continuing an earlier signing of this transaction: {} of {} signed.",
                session.received_from().count(),
                session.init.nonces.len()
            ));
            session.session_id()
        }
        None => {
            // One transaction at a time, because an unfinished one holds its nonce streams.
            let stale: Vec<SignSessionId> = wallet
                .coordinator
                .active_signing_sessions()
                .map(|s| s.session_id())
                .collect();
            if !stale.is_empty() {
                ui.info("Abandoning an unfinished signing of a different transaction.");
                for id in stale {
                    wallet.coordinator.cancel_sign_session(id);
                }
            }
            let signers = choose_signers(wallet, devices, ui, key, interactive)?;
            prepare_nonces(
                wallet,
                devices,
                ui,
                &signers,
                n_signatures,
                interactive,
                rng,
            )?;
            let id =
                wallet
                    .coordinator
                    .start_sign(key.access_structure_ref, task, &signers, rng)?;
            wallet.save()?;
            id
        }
    };

    match collect_shares(wallet, devices, ui, session_id, interactive)? {
        Some(signatures) => {
            let signed = scoped.attach_signatures_to_psbt(&signatures, psbt)?;
            wallet.coordinator.forget_finished_sign_session(session_id);
            wallet.save()?;
            Ok(Signed::Complete(signed))
        }
        None => {
            let session = &wallet.coordinator.active_signing_sessions_by_ssid()[&session_id];
            let (have, need) = (session.received_from().count(), session.init.nonces.len());
            ui.info(&format!(
                "{have} of {need} signed so far. Connect the next device and sign again to continue."
            ));
            Ok(Signed::Partial { have, need })
        }
    }
}

/// The signing group has to be fixed before anyone signs, because each signature share depends
/// on who else is signing.
fn choose_signers(
    wallet: &mut Wallet,
    devices: &mut impl Devices,
    ui: &mut impl Ui,
    key: &Key,
    interactive: bool,
) -> Result<BTreeSet<DeviceId>> {
    let t = key.threshold as usize;
    let all: Vec<DeviceId> = key.devices.keys().copied().collect();
    if t == all.len() {
        return Ok(all.into_iter().collect());
    }
    // Give the rest of a daisy chain a moment to announce.
    devices.next_event(Duration::from_millis(300))?;
    let connected = devices.connected();
    wallet.note_names(&connected)?;
    let here: Vec<DeviceId> = all
        .iter()
        .filter(|d| connected.contains_key(d))
        .copied()
        .collect();
    if here.len() >= t {
        return Ok(here.into_iter().take(t).collect());
    }
    ensure!(
        interactive,
        "{} of the {t} devices needed to sign are connected. Connect {t} at once, or run `frost-hwi sign` to sign with one device at a time.",
        here.len()
    );
    for (i, id) in all.iter().enumerate() {
        let note = if connected.contains_key(id) {
            " (connected)"
        } else {
            ""
        };
        ui.info(&format!("  {}. {}{note}", i + 1, wallet.device_label(*id)));
    }
    let answer = ui.ask(&format!(
        "Which {t} devices will sign? Enter their numbers, like 1,3: "
    ))?;
    let chosen = answer
        .split([',', ' '])
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| {
            let n: usize = s.parse().map_err(|_| anyhow!("'{s}' isn't a number"))?;
            all.get(n.wrapping_sub(1))
                .copied()
                .ok_or_else(|| anyhow!("there's no device {n}"))
        })
        .collect::<Result<BTreeSet<_>>>()?;
    ensure!(chosen.len() == t, "choose exactly {t} different devices");
    Ok(chosen)
}

/// Makes sure each signer has nonces for `n_signatures` signatures, topping up those that don't
/// when they are connected.
fn prepare_nonces(
    wallet: &mut Wallet,
    devices: &mut impl Devices,
    ui: &mut impl Ui,
    signers: &BTreeSet<DeviceId>,
    n_signatures: usize,
    interactive: bool,
    rng: &mut impl RngCore,
) -> Result<()> {
    let ready = |wallet: &Wallet, id: &DeviceId| {
        wallet
            .coordinator
            .nonces_available(*id)
            .values()
            .any(|n| *n as usize >= n_signatures)
    };
    let mut short: BTreeSet<DeviceId> = signers
        .iter()
        .filter(|d| !ready(wallet, d))
        .copied()
        .collect();
    while !short.is_empty() {
        let connected = devices.connected();
        let here: BTreeSet<DeviceId> = short
            .iter()
            .filter(|d| connected.contains_key(d))
            .copied()
            .collect();
        if here.is_empty() {
            ui.info(&format!(
                "Plug in {} so it can get ready to sign.",
                names(wallet, &short)
            ));
            wait_for(devices, (!interactive).then_some(IDLE), |c| {
                short.iter().any(|d| c.contains_key(d))
            })?;
            continue;
        }
        replenish_nonces(wallet, devices, ui, &here, rng)?;
        if let Some(id) = here.iter().find(|d| !ready(wallet, d)) {
            bail!(
                "{} can't sign {n_signatures} inputs in one go. Split the transaction into smaller ones.",
                wallet.device_label(*id)
            );
        }
        short.retain(|d| !ready(wallet, d));
    }
    Ok(())
}

/// Asks each connected signer that hasn't signed yet, until all have (`Some`), or, when not
/// interactive, until no signer that still has to sign is connected (`None`).
fn collect_shares(
    wallet: &mut Wallet,
    devices: &mut impl Devices,
    ui: &mut impl Ui,
    session_id: SignSessionId,
    interactive: bool,
) -> Result<Option<Vec<EncodedSignature>>> {
    let mut sent = BTreeSet::new();
    let mut requests: BTreeMap<DeviceId, u32> = BTreeMap::new();
    let mut last_progress = Instant::now();
    let mut signed_this_run = false;
    let mut told: Option<BTreeSet<DeviceId>> = None;
    loop {
        let connected = devices.connected();
        wallet.note_names(&connected)?;
        let session = wallet
            .coordinator
            .active_signing_sessions_by_ssid()
            .get(&session_id)
            .ok_or_else(|| anyhow!("signing session disappeared"))?;
        let remaining: BTreeSet<DeviceId> = session
            .init
            .nonces
            .keys()
            .filter(|d| !session.has_received_from(**d))
            .copied()
            .collect();
        let have = session.init.nonces.len() - remaining.len();
        let need = session.init.nonces.len();

        let to_ask: Vec<DeviceId> = remaining
            .iter()
            .filter(|d| connected.contains_key(d) && !sent.contains(*d))
            .copied()
            .collect();
        for device_id in to_ask {
            let label = wallet.device_label(device_id);
            let n = requests.entry(device_id).or_default();
            *n += 1;
            ensure!(
                *n <= MAX_REQUESTS,
                "{label} keeps disconnecting instead of signing"
            );
            ui.info(&format!("Check the transaction on {label} and confirm."));
            let request = wallet.coordinator.request_device_sign(
                session_id,
                device_id,
                wallet.encryption_key,
            );
            send_all(devices, [CoordinatorSend::from(request)]);
            sent.insert(device_id);
        }
        wallet.save()?;

        let any_here = remaining.iter().any(|d| connected.contains_key(d));
        if !interactive && (last_progress.elapsed() >= IDLE || (!any_here && signed_this_run)) {
            return Ok(None);
        }
        if !any_here && told.as_ref() != Some(&remaining) {
            ui.info(&format!(
                "{have} of {need} signed. Plug in {} next.",
                names(wallet, &remaining)
            ));
            told = Some(remaining);
        }

        match devices.next_event(TICK)? {
            Some(Event::Changed) => {
                // A device that comes back has forgotten the request; ask it again.
                let connected = devices.connected();
                sent.retain(|d| connected.contains_key(d));
            }
            Some(Event::Message {
                from,
                body: DeviceSendBody::Core(message),
            }) => {
                for to_user in recv(wallet, devices, from, message)? {
                    match to_user {
                        CoordinatorToUserMessage::Signing(
                            CoordinatorToUserSigningMessage::Signed {
                                session_id: id,
                                signatures,
                            },
                        ) if id == session_id => return Ok(Some(signatures)),
                        CoordinatorToUserMessage::Signing(
                            CoordinatorToUserSigningMessage::GotShare {
                                from,
                                session_id: id,
                            },
                        ) if id == session_id => {
                            ui.info(&format!("{} signed", wallet.device_label(from)));
                            last_progress = Instant::now();
                            signed_this_run = true;
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
}

/// Rebuilds a key from the devices that hold it, needing as many as its threshold. They can be
/// connected one at a time, and an interrupted restore continues where it stopped. The key
/// records only the devices seen; run it again with another device connected to add that one.
///
/// Devices say which shares they hold without asking their owner, and include only public
/// information: each share's image, the key's name and threshold. From threshold-many images
/// the coordinator recovers the key's public polynomial, which is everything keygen gave us. So
/// this also takes over a key made in the Frostsnap app.
pub fn restore(
    wallet: &mut Wallet,
    devices: &mut impl Devices,
    ui: &mut impl Ui,
    network: Option<Network>,
    rng: &mut impl RngCore,
) -> Result<Key> {
    let in_progress: Vec<_> = wallet
        .coordinator
        .restoring()
        .filter(|r| network.is_none_or(|n| r.key_purpose == KeyPurpose::Bitcoin(n)))
        .collect();
    let mut restoration = match &in_progress[..] {
        [] => None,
        [one] => {
            ui.info(&format!("Continuing to restore '{}'.", one.key_name));
            Some(one.restoration_id)
        }
        several => {
            for (i, r) in several.iter().enumerate() {
                ui.info(&format!("  {}. {}", i + 1, r.key_name));
            }
            let n: usize = ui.ask("Which restore should continue? ")?.trim().parse()?;
            Some(
                several
                    .get(n.wrapping_sub(1))
                    .ok_or_else(|| anyhow!("there's no {n}"))?
                    .restoration_id,
            )
        }
    };
    ui.info("Connect the devices that hold the key. You need as many as its threshold, and they can come one at a time.");

    let mut asked = BTreeSet::new();
    let mut answered = BTreeSet::new();
    let mut added_to = None;
    let key_id = loop {
        let connected = devices.connected();
        if let Some(id) = restoration {
            let state = wallet
                .coordinator
                .get_restoration_state(id)
                .ok_or_else(|| anyhow!("restore disappeared"))?;
            if state.is_restorable() {
                let access_structure_ref = wallet
                    .coordinator
                    .finish_restoring(id, wallet.encryption_key, rng)
                    .map_err(|e| anyhow!("couldn't finish restoring: {e:?}"))?;
                break access_structure_ref.key_id;
            }
        } else if let Some(key_id) = added_to {
            if connected.keys().all(|d| answered.contains(d)) {
                break key_id;
            }
        }
        wallet.note_names(&connected)?;
        asked.retain(|d| connected.contains_key(d));
        for id in connected.keys() {
            if asked.insert(*id) {
                send_all(devices, wallet.coordinator.request_held_shares(*id));
            }
        }
        if let Some(Event::Message {
            from,
            body: DeviceSendBody::Core(message),
        }) = devices.next_event(TICK)?
        {
            for to_user in recv(wallet, devices, from, message)? {
                if let CoordinatorToUserMessage::Restoration(ToUserRestoration::GotHeldShares {
                    held_by,
                    shares,
                }) = to_user
                {
                    answered.insert(held_by);
                    let added =
                        take_shares(wallet, ui, &mut restoration, held_by, shares, network, rng)?;
                    added_to = added_to.or(added);
                    wallet.save()?;
                }
            }
        }
    };

    wallet.save()?;
    let key = key_for(wallet, key_id)?;
    consolidate(wallet, devices, ui, &key)?;

    // Our nonce cache starts empty, so fill it while devices are here.
    let connected = devices.connected();
    let here: BTreeSet<DeviceId> = key
        .devices
        .keys()
        .filter(|d| connected.contains_key(d))
        .copied()
        .collect();
    replenish_nonces(wallet, devices, ui, &here, rng)?;
    Ok(key)
}

/// Adds the shares a device holds to the restore, starting one if there isn't one yet. A share
/// of a key already in the wallet, from a device the wallet doesn't know about, is added to that
/// key, and its ID returned.
fn take_shares(
    wallet: &mut Wallet,
    ui: &mut impl Ui,
    restoration: &mut Option<RestorationId>,
    held_by: DeviceId,
    shares: Vec<HeldShare2>,
    network: Option<Network>,
    rng: &mut impl RngCore,
) -> Result<Option<frostsnap_core::KeyId>> {
    let label = wallet.device_label(held_by);
    let mut wanted = vec![];
    let mut added_to = None;
    for share in shares {
        if network.is_some_and(|n| share.purpose.is_some_and(|p| p != KeyPurpose::Bitcoin(n))) {
            continue;
        }
        let name = share.key_name.clone().unwrap_or_default();
        let known = share
            .access_structure_ref
            .and_then(|r| Some((r, wallet.coordinator.get_access_structure(r)?)));
        match known {
            Some((_, access_structure)) if access_structure.contains_device(held_by) => {
                ui.info(&format!(
                    "{label} holds '{name}', which is already in this wallet."
                ));
            }
            Some((access_structure_ref, _)) => {
                let share = RecoverShare {
                    held_by,
                    held_share: share,
                };
                wallet
                    .coordinator
                    .recover_share(access_structure_ref, &share, wallet.encryption_key)
                    .map_err(|e| anyhow!("can't add {label} to '{name}': {e:?}"))?;
                ui.info(&format!("Added {label} to '{name}'."));
                added_to = Some(access_structure_ref.key_id);
            }
            None => wanted.push(share),
        }
    }

    match *restoration {
        Some(id) => {
            for held_share in wanted {
                let state = wallet
                    .coordinator
                    .get_restoration_state(id)
                    .expect("checked by caller");
                if state
                    .access_structure
                    .has_got_share_image(held_by, held_share.share_image)
                {
                    continue;
                }
                let share = RecoverShare {
                    held_by,
                    held_share,
                };
                match wallet.coordinator.add_recovery_share_to_restoration(
                    id,
                    &share,
                    wallet.encryption_key,
                ) {
                    Ok(()) => restore_progress(wallet, ui, id),
                    Err(_) => ui.info(&format!("{label} holds a share of a different key.")),
                }
            }
        }
        None => {
            let held_share = match wanted.len() {
                0 => {
                    if added_to.is_none() {
                        ui.info(&format!("{label} holds no key to restore."));
                    }
                    return Ok(added_to);
                }
                1 => wanted.remove(0),
                _ => {
                    for (i, share) in wanted.iter().enumerate() {
                        ui.info(&format!(
                            "  {}. {}",
                            i + 1,
                            share.key_name.as_deref().unwrap_or("(unnamed)")
                        ));
                    }
                    let n: usize = ui
                        .ask(&format!("{label} holds several keys. Which one? "))?
                        .trim()
                        .parse()?;
                    ensure!((1..=wanted.len()).contains(&n), "there's no {n}");
                    wanted.remove(n - 1)
                }
            };
            let id = RestorationId::new(rng);
            wallet
                .coordinator
                .start_restoring_key_from_recover_share(
                    &RecoverShare {
                        held_by,
                        held_share,
                    },
                    id,
                )
                .map_err(|e| anyhow!("can't restore from {label}: {e:?}"))?;
            *restoration = Some(id);
            restore_progress(wallet, ui, id);
        }
    }
    Ok(added_to)
}

fn restore_progress(wallet: &Wallet, ui: &mut impl Ui, id: RestorationId) {
    let Some(state) = wallet.coordinator.get_restoration_state(id) else {
        return;
    };
    let count = state.status().share_count();
    ui.info(&format!(
        "'{}': {} of {} shares.",
        state.key_name,
        count.got.unwrap_or(0),
        count
            .needed
            .map_or_else(|| "?".to_string(), |n| n.to_string())
    ));
}

/// A device whose share was itself restored from a written backup holds it in a form that
/// isn't tied to the key yet. Its owner confirms on it to finish.
fn consolidate(
    wallet: &mut Wallet,
    devices: &mut impl Devices,
    ui: &mut impl Ui,
    key: &Key,
) -> Result<()> {
    let access_structure_ref = key.access_structure_ref;
    let pending: Vec<DeviceId> = key
        .devices
        .keys()
        .filter(|d| {
            wallet
                .coordinator
                .pending_physical_consolidations(**d)
                .contains(&access_structure_ref)
        })
        .copied()
        .collect();
    for device_id in pending {
        let label = wallet.device_label(device_id);
        ui.info(&format!(
            "{label} was restored from a written backup. Connect it and confirm on it to finish."
        ));
        wait_for(devices, None, |c| c.contains_key(&device_id))?;
        let send = wallet
            .coordinator
            .consolidate_pending_physical_backups(
                device_id,
                access_structure_ref,
                wallet.encryption_key,
            )
            .map_err(|e| anyhow!("{e:?}"))?;
        send_all(devices, send);
        'wait: loop {
            match devices.next_event(TICK)? {
                Some(Event::Message {
                    from,
                    body: DeviceSendBody::Core(message),
                }) => {
                    for to_user in recv(wallet, devices, from, message)? {
                        if let CoordinatorToUserMessage::Restoration(
                            ToUserRestoration::FinishedConsolidation { device_id: d, .. },
                        ) = to_user
                        {
                            if d == device_id {
                                break 'wait;
                            }
                        }
                    }
                }
                Some(Event::Changed) => ensure!(
                    devices.connected().contains_key(&device_id),
                    "{label} was disconnected"
                ),
                _ => {}
            }
        }
        wallet.save()?;
    }
    Ok(())
}

/// The keys to offer Core as signers. Core uses one signer at a time and fails when offered
/// several, as it would with two hardware wallets plugged in. So when there is more than one
/// key, offer only those with a device connected. `connected` scans USB and is only called then.
pub fn signer_keys(
    keys: Vec<Key>,
    connected: impl FnOnce() -> Result<BTreeSet<DeviceId>>,
) -> Result<Vec<Key>> {
    if keys.len() <= 1 {
        return Ok(keys);
    }
    let connected = connected()?;
    Ok(keys
        .into_iter()
        .filter(|k| k.devices.keys().any(|d| connected.contains(d)))
        .collect())
}

/// Shows receive address `index` on one device holding the key and returns it. The device only
/// displays; the user compares it with what their wallet shows.
pub fn display_address(
    devices: &mut impl Devices,
    ui: &mut impl Ui,
    key: &Key,
    index: u32,
) -> Result<Address> {
    let address = key.address(Keychain::External, index)?;
    let derivation_index =
        NormalIndex::new(index).ok_or_else(|| anyhow!("index {index} is hardened"))?;
    ui.info(&format!("Connect a device holding '{}'.", key.name));
    let connected = wait_for(devices, Some(Duration::from_secs(60)), |c| {
        key.devices.keys().any(|d| c.contains_key(d))
    })?;
    let device = *key
        .devices
        .keys()
        .find(|d| connected.contains_key(d))
        .expect("waited for one");
    devices.send(CoordinatorSendMessage::to(
        device,
        CoordinatorSendBody::Core(CoordinatorToDeviceMessage::ScreenVerify(
            ScreenVerify::VerifyAddress {
                master_appkey: key.master_appkey,
                derivation_index,
            },
        )),
    ));
    devices.flush()?;
    Ok(address)
}

/// For each connected device holding the key: show its backup, then have the user enter it back
/// on the device to check it was written down correctly.
pub fn backup(
    wallet: &mut Wallet,
    devices: &mut impl Devices,
    ui: &mut impl Ui,
    key: &Key,
) -> Result<()> {
    ui.info(&format!(
        "Connect the devices holding '{}' to back up.",
        key.name
    ));
    wait_for(devices, None, |c| {
        key.devices.keys().any(|d| c.contains_key(d))
    })?;
    let connected = settle(devices)?;
    wallet.note_names(&connected)?;
    let targets: Vec<DeviceId> = key
        .devices
        .keys()
        .filter(|d| connected.contains_key(d))
        .copied()
        .collect();

    for device_id in targets {
        let name = wallet.device_label(device_id);
        let sends = wallet.coordinator.request_device_display_backup(
            device_id,
            key.access_structure_ref,
            wallet.encryption_key,
        )?;
        send_all(devices, sends);
        ui.info(&format!(
            "{name}: write down the backup shown on the device, then confirm on it."
        ));
        wait_for_misc(devices, device_id, |m| {
            matches!(
                m,
                CommsMisc::BackupRecorded | CommsMisc::DisplayBackupConfrimed
            )
        })?;

        let sends = wallet.coordinator.request_device_check_backup(
            device_id,
            key.access_structure_ref,
            wallet.encryption_key,
        )?;
        send_all(devices, sends);
        ui.info(&format!(
            "{name}: now enter the backup you wrote down on the device to check it."
        ));
        let share_index = key.devices[&device_id];
        let access_structure_ref = key.access_structure_ref;
        wait_for_misc(devices, device_id, |m| {
            matches!(m, CommsMisc::BackupChecked { access_structure_ref: a, share_index: s }
                if *a == access_structure_ref && *s == share_index)
        })?;
        ui.info(&format!("{name}: backup checked."));
    }
    wallet.save()?;
    Ok(())
}

/// Tells the devices to stop whatever they are showing.
pub fn cancel_all(devices: &mut impl Devices) -> Result<()> {
    devices.send(CoordinatorSendMessage {
        target_destinations: Destination::All,
        message_body: CoordinatorSendBody::Cancel,
    });
    devices.flush()
}

/// Opens or tops up nonce streams on `targets`. Each device answers every request, even when it
/// has nothing new to give.
fn replenish_nonces(
    wallet: &mut Wallet,
    devices: &mut impl Devices,
    ui: &mut impl Ui,
    targets: &BTreeSet<DeviceId>,
    rng: &mut impl RngCore,
) -> Result<()> {
    let request = wallet
        .coordinator
        .maybe_request_nonce_replenishment(targets, NONCE_STREAMS, rng);
    let mut waiting: BTreeMap<DeviceId, usize> = BTreeMap::new();
    for (device_id, open) in request.into_open_nonce_streams() {
        if open.streams.is_empty() {
            continue;
        }
        devices.send(CoordinatorSendMessage::to(
            device_id,
            CoordinatorSendBody::Core(open.into()),
        ));
        *waiting.entry(device_id).or_default() += 1;
    }
    if !waiting.is_empty() {
        ui.info("Devices are preparing to sign. This can take a minute.");
    }
    while !waiting.is_empty() {
        match devices.next_event(TICK)? {
            Some(Event::Changed) => {
                ensure!(
                    all_connected(devices, waiting.keys()),
                    "a device was disconnected while preparing to sign"
                );
            }
            Some(Event::Message {
                from,
                body: DeviceSendBody::Core(message),
            }) => {
                for to_user in recv(wallet, devices, from, message)? {
                    if let CoordinatorToUserMessage::ReplenishedNonces { device_id } = to_user {
                        if let Some(n) = waiting.get_mut(&device_id) {
                            *n -= 1;
                            if *n == 0 {
                                waiting.remove(&device_id);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    wallet.save()
}

fn name_device(
    wallet: &Wallet,
    devices: &mut impl Devices,
    ui: &mut impl Ui,
    id: DeviceId,
) -> Result<()> {
    let answer = ui.ask(&format!(
        "{} has no name. Name it: ",
        wallet.device_label(id)
    ))?;
    let name = DeviceName::try_from(answer.trim()).map_err(|_| anyhow!("that name is too long"))?;
    devices.send(CoordinatorSendMessage::to(
        id,
        CoordinatorSendBody::Naming(NameCommand::Preview(name.clone())),
    ));
    ui.info("Confirm the name on the device.");
    let want = Some(name.to_string());
    wait_for(devices, None, |c| c.get(&id) == Some(&want))?;
    Ok(())
}

fn key_for(wallet: &Wallet, key_id: frostsnap_core::KeyId) -> Result<Key> {
    wallet
        .keys()
        .into_iter()
        .find(|k| k.access_structure_ref.key_id == key_id)
        .ok_or_else(|| anyhow!("key missing from wallet"))
}

/// Feeds a device's message to the coordinator, sends on whatever it wants sent, and returns
/// what it has to tell the user.
fn recv(
    wallet: &mut Wallet,
    devices: &mut impl Devices,
    from: DeviceId,
    message: DeviceToCoordinatorMessage,
) -> Result<Vec<CoordinatorToUserMessage>> {
    let sends = wallet
        .coordinator
        .recv_device_message(from, message)
        .map_err(|e| anyhow!("{e}"))?;
    Ok(send_all(devices, sends))
}

fn send_all(
    devices: &mut impl Devices,
    sends: impl IntoIterator<Item = CoordinatorSend>,
) -> Vec<CoordinatorToUserMessage> {
    let mut to_user = vec![];
    for send in sends {
        match send {
            CoordinatorSend::ToDevice {
                message,
                destinations,
            } => devices.send(CoordinatorSendMessage {
                target_destinations: Destination::from(destinations),
                message_body: CoordinatorSendBody::Core(message),
            }),
            CoordinatorSend::ToUser(message) => to_user.push(message),
        }
    }
    to_user
}

/// Waits until the connected devices satisfy `done`.
fn wait_for(
    devices: &mut impl Devices,
    timeout: Option<Duration>,
    done: impl Fn(&BTreeMap<DeviceId, Option<String>>) -> bool,
) -> Result<BTreeMap<DeviceId, Option<String>>> {
    let deadline = timeout.map(|t| Instant::now() + t);
    loop {
        let connected = devices.connected();
        if done(&connected) {
            return Ok(connected);
        }
        if deadline.is_some_and(|d| Instant::now() >= d) {
            bail!("timed out waiting for devices");
        }
        devices.next_event(TICK)?;
    }
}

/// Waits for at least one device, then until nothing changes for [`SETTLE`].
fn settle(devices: &mut impl Devices) -> Result<BTreeMap<DeviceId, Option<String>>> {
    wait_for(devices, None, |c| !c.is_empty())?;
    let mut quiet_since = Instant::now();
    loop {
        if devices.next_event(TICK)?.is_some() {
            quiet_since = Instant::now();
        }
        let connected = devices.connected();
        if !connected.is_empty() && quiet_since.elapsed() >= SETTLE {
            return Ok(connected);
        }
    }
}

fn wait_for_misc(
    devices: &mut impl Devices,
    device_id: DeviceId,
    done: impl Fn(&CommsMisc) -> bool,
) -> Result<()> {
    loop {
        match devices.next_event(TICK)? {
            Some(Event::Message {
                from,
                body: DeviceSendBody::Misc(misc),
            }) if from == device_id && done(&misc) => return Ok(()),
            Some(Event::Changed) => ensure!(
                devices.connected().contains_key(&device_id),
                "the device was disconnected"
            ),
            _ => {}
        }
    }
}

fn all_connected<'a>(devices: &impl Devices, ids: impl IntoIterator<Item = &'a DeviceId>) -> bool {
    let connected = devices.connected();
    ids.into_iter().all(|id| connected.contains_key(id))
}

fn names(wallet: &Wallet, ids: &BTreeSet<DeviceId>) -> String {
    ids.iter()
        .map(|id| wallet.device_label(*id))
        .collect::<Vec<_>>()
        .join(" or ")
}

/// Runs the flows against frostsnap_core's device code in-process, so the whole protocol is
/// exercised without hardware. The simulated user confirms everything on every device, and can
/// plug devices in and out.
#[cfg(test)]
mod test {
    use super::*;
    use frostsnap_core::device::{DevicePrf, DeviceToUserMessage, FrostSigner};
    use frostsnap_core::message::{signing::DeviceSigning, DeviceSend};
    use frostsnap_core::schnorr_fun::frost::Fingerprint;
    use miniscript::bitcoin::{
        absolute::LockTime, secp256k1::Secp256k1, transaction::Version, Amount, OutPoint,
        PublicKey, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Witness,
    };
    use miniscript::psbt::PsbtExt;
    use miniscript::Descriptor;
    use rand_chacha::{rand_core::SeedableRng, ChaCha20Rng};
    use std::collections::VecDeque;
    use std::path::PathBuf;
    use std::str::FromStr;

    // Keygen grinds the shared key to match a fingerprint; a short one keeps the test fast.
    const TEST_FINGERPRINT: Fingerprint = Fingerprint {
        bits_per_coeff: 2,
        max_bits_total: 6,
        tag: "test",
    };

    struct Prf;
    impl DevicePrf for Prf {
        fn prf(&mut self, message: &[&[u8]]) -> [u8; 32] {
            use frostsnap_core::sha2::{Digest, Sha256};
            let mut hash = Sha256::new();
            for part in message {
                hash.update(part);
            }
            hash.finalize().into()
        }
    }

    struct SimDevice {
        signer: FrostSigner,
        name: Option<String>,
        shown_address: Option<String>,
    }

    struct Sim {
        devices: BTreeMap<DeviceId, SimDevice>,
        /// The order devices were made in, so tests can name them.
        ids: Vec<DeviceId>,
        present: BTreeSet<DeviceId>,
        /// Devices that have sent something since they were last plugged in.
        answered: BTreeSet<DeviceId>,
        /// The user walks on: once the first device has answered, unplug it and plug in the
        /// second.
        walk: VecDeque<(DeviceId, DeviceId)>,
        events: VecDeque<Event>,
        rng: ChaCha20Rng,
    }

    impl Sim {
        fn new(names: &[Option<&str>], rng: &mut ChaCha20Rng) -> Self {
            let mut ids = vec![];
            let devices = names
                .iter()
                .map(|name| {
                    let mut signer = FrostSigner::new_random_with_nonce_batch_size(rng, 8, 10);
                    signer.keygen_fingerprint = TEST_FINGERPRINT;
                    let device = SimDevice {
                        signer,
                        name: name.map(str::to_owned),
                        shown_address: None,
                    };
                    ids.push(device.signer.device_id());
                    (device.signer.device_id(), device)
                })
                .collect();
            Self {
                present: ids.iter().copied().collect(),
                ids,
                devices,
                answered: Default::default(),
                walk: Default::default(),
                events: Default::default(),
                rng: ChaCha20Rng::from_rng(rng).unwrap(),
            }
        }

        /// Exactly these devices are plugged in.
        fn plug_only(&mut self, which: &[usize]) {
            self.present = which.iter().map(|i| self.ids[*i]).collect();
            self.answered.clear();
            self.events.push_back(Event::Changed);
        }

        fn walk(&mut self, from: usize, to: usize) {
            self.walk.push_back((self.ids[from], self.ids[to]));
        }

        fn handle(&mut self, id: DeviceId, sends: impl IntoIterator<Item = DeviceSend>) {
            for send in sends {
                match send {
                    DeviceSend::ToCoordinator(message) => {
                        self.answered.insert(id);
                        self.events.push_back(Event::Message {
                            from: id,
                            body: DeviceSendBody::Core(*message),
                        })
                    }
                    DeviceSend::ToUser(message) => self.user(id, *message),
                }
            }
        }

        fn user(&mut self, id: DeviceId, message: DeviceToUserMessage) {
            let device = self.devices.get_mut(&id).unwrap();
            match message {
                DeviceToUserMessage::CheckKeyGen { phase } => {
                    let ack = device
                        .signer
                        .keygen_ack(*phase, &mut Prf, &mut self.rng)
                        .unwrap();
                    self.handle(id, ack);
                }
                DeviceToUserMessage::SignatureRequest { phase } => {
                    let sends = device.signer.sign_ack(*phase, &mut Prf).unwrap();
                    self.handle(id, sends);
                }
                DeviceToUserMessage::NonceJobs(mut batch) => {
                    batch.run_until_finished(&mut Prf);
                    let segments = batch.into_segments();
                    self.handle(
                        id,
                        [DeviceSend::ToCoordinator(Box::new(
                            DeviceToCoordinatorMessage::Signing(DeviceSigning::NonceResponse {
                                segments,
                            }),
                        ))],
                    );
                }
                DeviceToUserMessage::VerifyAddress { address, .. } => {
                    device.shown_address = Some(address.to_string());
                }
                _ => {}
            }
        }
    }

    impl Devices for Sim {
        fn send(&mut self, message: CoordinatorSendMessage) {
            let targets: Vec<DeviceId> = match message.target_destinations {
                Destination::All => self.present.iter().copied().collect(),
                Destination::Particular(ids) => ids.into_iter().collect(),
            };
            for id in targets {
                if !self.present.contains(&id) {
                    continue;
                }
                match message.message_body.clone() {
                    CoordinatorSendBody::Core(core) => {
                        let device = self.devices.get_mut(&id).unwrap();
                        let sends = device
                            .signer
                            .recv_coordinator_message(core, &mut self.rng)
                            .unwrap();
                        self.handle(id, sends);
                    }
                    CoordinatorSendBody::Naming(NameCommand::Preview(name)) => {
                        self.devices.get_mut(&id).unwrap().name = Some(name.to_string());
                        self.events.push_back(Event::Changed);
                    }
                    _ => {}
                }
            }
        }

        fn next_event(&mut self, timeout: Duration) -> Result<Option<Event>> {
            if let Some(event) = self.events.pop_front() {
                return Ok(Some(event));
            }
            if let Some((from, to)) = self.walk.front().copied() {
                if self.answered.contains(&from) {
                    self.walk.pop_front();
                    self.present.remove(&from);
                    self.present.insert(to);
                    self.answered.clear();
                    return Ok(Some(Event::Changed));
                }
            }
            std::thread::sleep(timeout.min(Duration::from_millis(10)));
            Ok(None)
        }

        fn connected(&self) -> BTreeMap<DeviceId, Option<String>> {
            self.present
                .iter()
                .map(|id| (*id, self.devices[id].name.clone()))
                .collect()
        }

        fn flush(&mut self) -> Result<()> {
            Ok(())
        }
    }

    struct ScriptedUser(VecDeque<String>);
    impl ScriptedUser {
        fn says(answers: &[&str]) -> Self {
            Self(answers.iter().map(|a| a.to_string()).collect())
        }
    }
    impl Ui for ScriptedUser {
        fn info(&mut self, _: &str) {}
        fn ask(&mut self, question: &str) -> Result<String> {
            Ok(self
                .0
                .pop_front()
                .unwrap_or_else(|| panic!("unexpected question: {question}")))
        }
    }

    fn test_dir(name: &str) -> PathBuf {
        let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("target/test-wallets")
            .join(name);
        let _ = std::fs::remove_dir_all(&dir);
        dir
    }

    fn open_wallet(dir: &std::path::Path) -> Wallet {
        let mut wallet = Wallet::open(dir).unwrap();
        wallet.coordinator.keygen_fingerprint = TEST_FINGERPRINT;
        wallet
    }

    #[test]
    fn core_is_offered_only_keys_with_a_device_connected() {
        let mut rng = ChaCha20Rng::from_seed([6; 32]);
        let mut sim = Sim::new(&[Some("A"), Some("B"), Some("C")], &mut rng);
        let mut wallet = open_wallet(&test_dir(
            "core_is_offered_only_keys_with_a_device_connected",
        ));
        sim.plug_only(&[0, 1]);
        let first = make_key(&mut wallet, &mut sim, 2, &mut rng);
        let only = signer_keys(wallet.keys(), || panic!("one key needs no scan")).unwrap();
        assert_eq!(only.len(), 1);

        sim.plug_only(&[1, 2]);
        let second = make_key(&mut wallet, &mut sim, 2, &mut rng);
        let offered = |plugged: &[usize]| {
            let connected = plugged.iter().map(|i| sim.ids[*i]).collect();
            signer_keys(wallet.keys(), || Ok(connected))
                .unwrap()
                .iter()
                .map(Key::fingerprint)
                .collect::<Vec<_>>()
        };
        assert_eq!(offered(&[0]), vec![first.fingerprint()]);
        assert_eq!(offered(&[2]), vec![second.fingerprint()]);
        assert_eq!(offered(&[]), vec![]);
        // B holds a share of both, so Core will be offered both and refuse.
        assert_eq!(offered(&[1]).len(), 2);
    }

    fn make_key(wallet: &mut Wallet, sim: &mut Sim, threshold: u16, rng: &mut ChaCha20Rng) -> Key {
        let mut user = ScriptedUser::says(&["y"]);
        keygen(
            wallet,
            sim,
            &mut user,
            threshold,
            "Family",
            Network::Signet,
            rng,
        )
        .unwrap()
    }

    /// Spends receive addresses 0 and 1, paying a foreign output and change index 3, filled in
    /// the way Core fills a PSBT before calling signtx.
    fn psbt_for(key: &Key) -> Psbt {
        let receive = key.descriptor(Keychain::External);
        let change = key.descriptor(Keychain::Internal);
        let funding = Transaction {
            version: Version::TWO,
            lock_time: LockTime::ZERO,
            input: vec![],
            output: (0..2)
                .map(|i| TxOut {
                    value: Amount::from_sat(50_000),
                    script_pubkey: key.address(Keychain::External, i).unwrap().script_pubkey(),
                })
                .collect(),
        };
        let foreign = PublicKey::from_str(
            "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798",
        )
        .unwrap();
        let tx = Transaction {
            version: Version::TWO,
            lock_time: LockTime::ZERO,
            input: (0..2)
                .map(|vout| TxIn {
                    previous_output: OutPoint::new(funding.compute_txid(), vout),
                    script_sig: ScriptBuf::new(),
                    sequence: Sequence::ENABLE_RBF_NO_LOCKTIME,
                    witness: Witness::new(),
                })
                .collect(),
            output: vec![
                TxOut {
                    value: Amount::from_sat(60_000),
                    script_pubkey: ScriptBuf::new_p2wpkh(&foreign.wpubkey_hash().unwrap()),
                },
                TxOut {
                    value: Amount::from_sat(39_000),
                    script_pubkey: key.address(Keychain::Internal, 3).unwrap().script_pubkey(),
                },
            ],
        };
        let mut psbt = Psbt::from_unsigned_tx(tx).unwrap();
        for i in 0..2 {
            psbt.inputs[i].witness_utxo = Some(funding.output[i].clone());
            psbt.update_input_with_descriptor(i, &receive.at_derivation_index(i as u32).unwrap())
                .unwrap();
        }
        psbt.update_output_with_descriptor(1, &change.at_derivation_index(3).unwrap())
            .unwrap();
        psbt
    }

    /// Finalizing runs miniscript's interpreter, which checks every signature against the
    /// transaction, independently of frostsnap_core.
    fn assert_fully_signed(signed: Signed) {
        let Signed::Complete(mut psbt) = signed else {
            panic!("expected every signature, got {signed:?}");
        };
        psbt.finalize_mut(&Secp256k1::verification_only())
            .expect("signatures verify");
    }

    #[test]
    fn keygen_sign_reopen_sign_display() {
        let dir = test_dir("keygen_sign_reopen_sign_display");
        let mut rng = ChaCha20Rng::from_seed([1; 32]);
        let mut sim = Sim::new(&[Some("Alice"), Some("Bob"), None], &mut rng);

        let mut wallet = open_wallet(&dir);
        let mut user = ScriptedUser::says(&["y", "Carol"]);
        let key = keygen(
            &mut wallet,
            &mut sim,
            &mut user,
            2,
            "Family",
            Network::Signet,
            &mut rng,
        )
        .unwrap();
        assert_eq!((key.threshold, key.devices.len()), (2, 3));
        assert!(sim.connected().values().all(|name| name.is_some()));

        let psbt = psbt_for(&key);
        let signed = sign_psbt(
            &mut wallet,
            &mut sim,
            &mut user,
            &key,
            &psbt,
            false,
            &mut rng,
        )
        .unwrap();
        assert_fully_signed(signed);

        // Everything a second run needs, including the nonce cache, comes back from disk.
        drop(wallet);
        let mut wallet = open_wallet(&dir);
        let reopened = wallet
            .key(Some(key.fingerprint()), Some(Network::Signet))
            .unwrap();
        assert_eq!(
            reopened.descriptor(Keychain::External),
            key.descriptor(Keychain::External)
        );
        assert_eq!(wallet.device_label(sim.ids[2]), "Carol");
        let signed = sign_psbt(
            &mut wallet,
            &mut sim,
            &mut user,
            &key,
            &psbt,
            false,
            &mut rng,
        )
        .unwrap();
        assert_fully_signed(signed);

        let expected = key.address(Keychain::External, 5).unwrap();
        let shown = display_address(&mut sim, &mut user, &key, 5).unwrap();
        assert_eq!(shown, expected);
        let device_shown: Vec<_> = sim
            .devices
            .values()
            .filter_map(|d| d.shown_address.clone())
            .collect();
        assert_eq!(device_shown, vec![expected.to_string()]);
    }

    /// Core's way: each `signtx` signs with whoever is connected and hands back a partial result,
    /// and the next call, even from a fresh process, carries on.
    #[test]
    fn core_signs_one_device_per_call() {
        let dir = test_dir("core_signs_one_device_per_call");
        let mut rng = ChaCha20Rng::from_seed([3; 32]);
        let mut sim = Sim::new(&[Some("Alice"), Some("Bob")], &mut rng);
        let mut wallet = open_wallet(&dir);
        let key = make_key(&mut wallet, &mut sim, 2, &mut rng);
        let psbt = psbt_for(&key);
        let mut user = ScriptedUser::says(&[]);

        sim.plug_only(&[0]);
        let first = sign_psbt(
            &mut wallet,
            &mut sim,
            &mut user,
            &key,
            &psbt,
            false,
            &mut rng,
        )
        .unwrap();
        assert!(matches!(first, Signed::Partial { have: 1, need: 2 }));

        drop(wallet);
        let mut wallet = open_wallet(&dir);
        sim.plug_only(&[1]);
        let second = sign_psbt(
            &mut wallet,
            &mut sim,
            &mut user,
            &key,
            &psbt,
            false,
            &mut rng,
        )
        .unwrap();
        assert_fully_signed(second);
    }

    /// With fewer devices than all of them needed, someone has to say which will sign. Core
    /// can't ask, so it is told to use `frost-hwi sign`, which asks and then waits for each.
    #[test]
    fn sign_asks_who_signs_then_walks_between_them() {
        let dir = test_dir("sign_asks_who_signs_then_walks_between_them");
        let mut rng = ChaCha20Rng::from_seed([4; 32]);
        let mut sim = Sim::new(&[Some("Alice"), Some("Bob"), Some("Carol")], &mut rng);
        let mut wallet = open_wallet(&dir);
        let key = make_key(&mut wallet, &mut sim, 2, &mut rng);
        let psbt = psbt_for(&key);

        sim.plug_only(&[0]);
        let mut nobody = ScriptedUser::says(&[]);
        let refused = sign_psbt(
            &mut wallet,
            &mut sim,
            &mut nobody,
            &key,
            &psbt,
            false,
            &mut rng,
        )
        .unwrap_err();
        assert!(refused.to_string().contains("frost-hwi sign"), "{refused}");

        // Numbered in the key's device order, which isn't the order they were made in.
        let number = |i: usize| 1 + key.devices.keys().position(|d| *d == sim.ids[i]).unwrap();
        let answer = format!("{},{}", number(0), number(2));
        let mut user = ScriptedUser::says(&[&answer]);
        sim.walk(0, 2);
        let signed = sign_psbt(
            &mut wallet,
            &mut sim,
            &mut user,
            &key,
            &psbt,
            true,
            &mut rng,
        )
        .unwrap();
        assert_fully_signed(signed);
    }

    /// An empty wallet gets the key back from the devices alone, one device at a time, and can
    /// then sign with it.
    #[test]
    fn restore_from_devices_one_at_a_time() {
        let mut rng = ChaCha20Rng::from_seed([5; 32]);
        let mut sim = Sim::new(&[Some("Alice"), Some("Bob"), Some("Carol")], &mut rng);
        let original = {
            let mut wallet = open_wallet(&test_dir("restore_original"));
            make_key(&mut wallet, &mut sim, 2, &mut rng)
        };

        let mut wallet = open_wallet(&test_dir("restore_from_devices_one_at_a_time"));
        let mut user = ScriptedUser::says(&[]);
        sim.plug_only(&[0]);
        sim.walk(0, 1);
        let restored = restore(
            &mut wallet,
            &mut sim,
            &mut user,
            Some(Network::Signet),
            &mut rng,
        )
        .unwrap();
        assert_eq!(restored.fingerprint(), original.fingerprint());
        assert_eq!(
            restored.descriptor(Keychain::External),
            original.descriptor(Keychain::External)
        );
        assert_eq!(restored.devices.len(), 2, "only the devices it saw");

        // Running it again with the third device connected adds that one.
        sim.plug_only(&[2]);
        let restored = restore(
            &mut wallet,
            &mut sim,
            &mut user,
            Some(Network::Signet),
            &mut rng,
        )
        .unwrap();
        assert_eq!(restored.devices, original.devices);

        sim.plug_only(&[0, 1, 2]);
        let signed = sign_psbt(
            &mut wallet,
            &mut sim,
            &mut user,
            &restored,
            &psbt_for(&restored),
            false,
            &mut rng,
        )
        .unwrap();
        assert_fully_signed(signed);
    }

    #[test]
    fn receive_index_from_core_desc() {
        let dir = test_dir("receive_index_from_core_desc");
        let mut rng = ChaCha20Rng::from_seed([2; 32]);
        let mut sim = Sim::new(&[Some("A"), Some("B")], &mut rng);
        let mut wallet = open_wallet(&dir);
        let mut user = ScriptedUser::says(&["y"]);
        let key = keygen(
            &mut wallet,
            &mut sim,
            &mut user,
            2,
            "K",
            Network::Regtest,
            &mut rng,
        )
        .unwrap();

        // What Core's InferDescriptor gives for receive address 7.
        let fp = key.fingerprint();
        let single_key = key
            .descriptor(Keychain::External)
            .at_derivation_index(7)
            .unwrap()
            .derived_descriptor(&Secp256k1::verification_only())
            .unwrap();
        let Descriptor::Tr(tr) = single_key else {
            unreachable!()
        };
        let xonly = tr.internal_key().inner.x_only_public_key().0;
        assert_eq!(
            key.receive_index(&format!("tr([{fp}/0/0/0/7]{xonly})"))
                .unwrap(),
            7
        );
        assert!(key
            .receive_index(&format!("tr([{fp}/0/0/1/7]{xonly})"))
            .is_err());
        assert!(key
            .receive_index(&format!("tr([00000000/0/0/0/7]{xonly})"))
            .is_err());
    }
}
