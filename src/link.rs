//! Frostsnap devices over USB serial. One port can carry a chain of devices, each plugged into
//! the one before it.

use crate::devices::{Devices, Event, INTERRUPTED};
use crate::wire::{self, Decoder};
use anyhow::Result;
use frostsnap_comms::{
    CoordinatorSendBody, CoordinatorSendMessage, Destination, DeviceSendBody, ReceiveSerial,
    BAUDRATE, MAGIC_BYTES_PERIOD,
};
use frostsnap_core::DeviceId;
use serialport::{SerialPort, SerialPortType};
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::time::{Duration, Instant};

const USB_VID: u16 = 12346;
const USB_PID: u16 = 4097;
const SCAN_PERIOD: Duration = Duration::from_millis(500);
const POLL_SLEEP: Duration = Duration::from_millis(5);

pub struct Link {
    ports: BTreeMap<String, Port>,
    devices: BTreeMap<DeviceId, Device>,
    events: VecDeque<Event>,
    last_scan: Option<Instant>,
    /// Ports we failed to open, so each failure is reported once.
    reported: HashSet<String>,
}

struct Device {
    port: String,
    /// Outer `None` until the device has said whether it has a name.
    name: Option<Option<String>>,
}

struct Port {
    io: Box<dyn SerialPort>,
    decoder: Decoder,
    handshake: Handshake,
    /// Devices on this port, nearest first.
    chain: Vec<DeviceId>,
    outbox: VecDeque<Vec<u8>>,
}

enum Handshake {
    AwaitingMagic {
        last_sent: Option<Instant>,
    },
    /// With the conch protocol the host may only write while it holds the conch, and gets it back
    /// with the next frame from the device.
    Done {
        conch: bool,
        holding_conch: bool,
    },
}

impl Link {
    pub fn new() -> Self {
        Self {
            ports: Default::default(),
            devices: Default::default(),
            events: Default::default(),
            last_scan: None,
            reported: Default::default(),
        }
    }

    fn scan(&mut self) {
        if self.last_scan.is_some_and(|t| t.elapsed() < SCAN_PERIOD) {
            return;
        }
        self.last_scan = Some(Instant::now());

        let mut names: Vec<String> = serialport::available_ports()
            .unwrap_or_default()
            .into_iter()
            .filter(|p| {
                matches!(&p.port_type, SerialPortType::UsbPort(usb) if usb.vid == USB_VID && usb.pid == USB_PID)
            })
            .map(|p| p.port_name)
            .collect();
        // macOS lists each device as both /dev/tty.* and /dev/cu.*; only cu works for this.
        let cu: HashSet<String> = names
            .iter()
            .filter_map(|n| n.strip_prefix("/dev/cu.").map(str::to_owned))
            .collect();
        names.retain(|n| {
            n.strip_prefix("/dev/tty.")
                .is_none_or(|rest| !cu.contains(rest))
        });

        for name in names {
            if self.ports.contains_key(&name) {
                continue;
            }
            match serialport::new(&name, BAUDRATE)
                .timeout(Duration::from_secs(5))
                .open()
            {
                Ok(io) => {
                    self.reported.remove(&name);
                    self.ports.insert(
                        name,
                        Port {
                            io,
                            decoder: Decoder::default(),
                            handshake: Handshake::AwaitingMagic { last_sent: None },
                            chain: vec![],
                            outbox: Default::default(),
                        },
                    );
                }
                Err(e) => {
                    if self.reported.insert(name.clone()) {
                        eprintln!("frost-hwi: can't open {name}: {e}");
                        if e.to_string().contains("ermission") {
                            eprintln!("frost-hwi: on Linux this usually means the udev rules aren't installed");
                        }
                    }
                }
            }
        }
    }

    fn poll(&mut self) {
        self.scan();
        let names: Vec<String> = self.ports.keys().cloned().collect();
        for name in names {
            if let Err(e) = self.poll_port(&name) {
                eprintln!("frost-hwi: dropping {name}: {e}");
                self.drop_port(&name);
            }
        }
    }

    fn poll_port(&mut self, name: &str) -> Result<()> {
        let port = self.ports.get_mut(name).expect("exists");
        let available = port.io.bytes_to_read()? as usize;
        if available > 0 {
            // USB serial can deliver fewer bytes than `bytes_to_read` reported; `read` returns
            // however many actually arrived, whereas `read_exact` would block until the 5s
            // timeout and then drop the port.
            let mut buf = vec![0u8; available];
            let n = port.io.read(&mut buf)?;
            port.decoder.push(&buf[..n]);
        }

        if let Handshake::AwaitingMagic { last_sent } = &mut port.handshake {
            if let Some(features) = port.decoder.find_magic_bytes() {
                port.handshake = Handshake::Done {
                    conch: features.conch_enabled,
                    holding_conch: true,
                };
            } else {
                if last_sent
                    .is_none_or(|t| t.elapsed() >= Duration::from_millis(MAGIC_BYTES_PERIOD))
                {
                    port.io.write_all(&wire::magic_bytes())?;
                    port.io.flush()?;
                    *last_sent = Some(Instant::now());
                }
                return Ok(());
            }
        }

        while let Some(frame) = self
            .ports
            .get_mut(name)
            .expect("exists")
            .decoder
            .next_frame()?
        {
            let port = self.ports.get_mut(name).expect("exists");
            if let (
                Handshake::Done { holding_conch, .. },
                ReceiveSerial::Message(_) | ReceiveSerial::Conch,
            ) = (&mut port.handshake, &frame)
            {
                *holding_conch = true;
            }
            match frame {
                ReceiveSerial::Message(message) => match message.body.decode() {
                    Ok(body) => self.handle_message(name, message.from, body),
                    // A device newer than us may send things we can't decode.
                    Err(_) => continue,
                },
                ReceiveSerial::Reset => anyhow::bail!("device reset"),
                ReceiveSerial::MagicBytes(_) => anyhow::bail!("unexpected magic bytes"),
                _ => {}
            }
        }

        self.flush_port(name)
    }

    fn flush_port(&mut self, name: &str) -> Result<()> {
        let port = self.ports.get_mut(name).expect("exists");
        let Handshake::Done {
            conch,
            holding_conch,
        } = &mut port.handshake
        else {
            return Ok(());
        };
        if !*conch {
            while let Some(bytes) = port.outbox.pop_front() {
                port.io.write_all(&bytes)?;
            }
        } else if *holding_conch {
            if let Some(bytes) = port.outbox.pop_front() {
                port.io.write_all(&bytes)?;
            }
            port.io.write_all(&wire::conch())?;
            *holding_conch = false;
        }
        port.io.flush()?;
        Ok(())
    }

    fn handle_message(&mut self, port: &str, from: DeviceId, body: DeviceSendBody) {
        match body {
            DeviceSendBody::Announce { .. } => {
                if let Some(old) = self.devices.get(&from) {
                    let old_port = old.port.clone();
                    if let Some(p) = self.ports.get_mut(&old_port) {
                        p.chain.retain(|d| *d != from);
                    }
                }
                self.devices.insert(
                    from,
                    Device {
                        port: port.to_string(),
                        name: None,
                    },
                );
                let p = self.ports.get_mut(port).expect("exists");
                p.chain.push(from);
                p.outbox.push_back(wire::message(CoordinatorSendMessage::to(
                    from,
                    CoordinatorSendBody::AnnounceAck,
                )));
            }
            DeviceSendBody::SetName { name } => self.set_name(from, Some(name.to_string())),
            DeviceSendBody::NeedName => self.set_name(from, None),
            DeviceSendBody::DisconnectDownstream => {
                let p = self.ports.get_mut(port).expect("exists");
                if let Some(i) = p.chain.iter().position(|d| *d == from) {
                    let gone = p.chain.split_off(i + 1);
                    for id in gone {
                        self.devices.remove(&id);
                    }
                    self.events.push_back(Event::Changed);
                }
            }
            DeviceSendBody::Debug { message } => {
                let id = from.to_string();
                eprintln!(
                    "frost-hwi: device {} says: {message}",
                    &id[..id.len().min(8)]
                );
            }
            body => self.events.push_back(Event::Message { from, body }),
        }
    }

    fn set_name(&mut self, id: DeviceId, name: Option<String>) {
        if let Some(device) = self.devices.get_mut(&id) {
            device.name = Some(name);
            self.events.push_back(Event::Changed);
        }
    }

    fn drop_port(&mut self, name: &str) {
        if let Some(port) = self.ports.remove(name) {
            for id in port.chain {
                self.devices.remove(&id);
            }
            self.events.push_back(Event::Changed);
        }
    }
}

impl Link {
    /// Finds the devices plugged in now: waits until every port has finished its handshake and
    /// nothing new has arrived for a moment, or until `max` has passed. A daisy chain announces
    /// one device after another, which is why a short quiet period is needed.
    pub fn discover(&mut self, max: Duration) -> Result<BTreeSet<DeviceId>> {
        const QUIET: Duration = Duration::from_millis(1000);
        let start = Instant::now();
        let mut quiet_since = Instant::now();
        loop {
            if self.next_event(Duration::from_millis(100))?.is_some() {
                quiet_since = Instant::now();
            }
            let handshakes_done = self
                .ports
                .values()
                .all(|p| matches!(p.handshake, Handshake::Done { .. }));
            if self.ports.is_empty()
                || (handshakes_done && quiet_since.elapsed() >= QUIET)
                || start.elapsed() >= max
            {
                return Ok(self.connected().into_keys().collect());
            }
        }
    }
}

impl Default for Link {
    fn default() -> Self {
        Self::new()
    }
}

impl Devices for Link {
    fn send(&mut self, mut message: CoordinatorSendMessage) {
        let ports: BTreeSet<String> = match &mut message.target_destinations {
            Destination::All => self.ports.keys().cloned().collect(),
            Destination::Particular(targets) => {
                // Only name devices that are here, so a device further down the chain never
                // forwards a message for someone who isn't.
                targets.retain(|id| self.devices.contains_key(id));
                targets
                    .iter()
                    .map(|id| self.devices[id].port.clone())
                    .collect()
            }
        };
        let bytes = wire::message(message);
        for name in ports {
            if let Some(port) = self.ports.get_mut(&name) {
                port.outbox.push_back(bytes.clone());
            }
        }
    }

    fn next_event(&mut self, timeout: Duration) -> Result<Option<Event>> {
        let deadline = Instant::now() + timeout;
        loop {
            if INTERRUPTED.load(std::sync::atomic::Ordering::SeqCst) {
                anyhow::bail!("interrupted");
            }
            if let Some(event) = self.events.pop_front() {
                return Ok(Some(event));
            }
            self.poll();
            if !self.events.is_empty() {
                continue;
            }
            if Instant::now() >= deadline {
                return Ok(None);
            }
            std::thread::sleep(POLL_SLEEP);
        }
    }

    fn connected(&self) -> BTreeMap<DeviceId, Option<String>> {
        self.devices
            .iter()
            .filter_map(|(id, d)| Some((*id, d.name.clone()?)))
            .collect()
    }

    fn flush(&mut self) -> Result<()> {
        let deadline = Instant::now() + Duration::from_secs(10);
        while self.ports.values().any(|p| !p.outbox.is_empty()) {
            anyhow::ensure!(Instant::now() < deadline, "timed out writing to devices");
            self.poll();
            std::thread::sleep(POLL_SLEEP);
        }
        Ok(())
    }
}
