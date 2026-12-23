mod common;
#[path = "common/skipped.rs"]
mod skipped;

use common::cases::*;
use skipped::skipped;
use std::io::{ErrorKind, Read};
use std::net::UdpSocket;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

const LONGEST: Duration = Duration::from_secs(60);
const LEAST: Duration = Duration::from_millis(100);
const MACHINES: [(&str, &str); 2] = [("x86_64", ""), ("aarch64", ".bin")];

fn emulator(machine: &str) -> String {
    format!("qemu-system-{machine}")
}

fn is_there(machine: &str) -> bool {
    let there = Command::new(emulator(machine)).arg("--version").stdout(Stdio::null()).stderr(Stdio::null()).status().is_ok();
    if !there {
        skipped(&format!("programs without a system for {machine}"), &format!("there is no {} here (the packages qemu-system-x86 and qemu-system-arm bring it)", emulator(machine)));
    }
    there
}

fn built(program: &str, machine: &str, suffix: &str, options: &[&str]) -> PathBuf {
    let name = format!("bare-{}-{machine}{}{suffix}", program.replace('/', "-"), options.concat());
    let output = scratch().join(name);
    let target = format!("--target={machine}-none");
    let ran = compiler(&[&["build", program, &target, "--no-cache", "-o", output.to_str().unwrap()], options].concat());
    assert_eq!(ran.exit, 0, "{program} for {machine}: {}{}", ran.stdout, ran.stderr);
    output
}

struct Running(Child);

impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn started(machine: &str, image: &Path, options: &[&str]) -> Running {
    let mut c = Command::new(emulator(machine));
    if machine == "aarch64" {
        c.args(["-M", "virt"]);
    } else if std::fs::OpenOptions::new().read(true).write(true).open("/dev/kvm").is_ok() {
        c.arg("-enable-kvm");
    }
    c.args(["-cpu", "max", "-m", "128", "-display", "none", "-no-reboot", "-serial", "stdio", "-monitor", "none", "-kernel"]).arg(image).args(options);
    Running(c.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap())
}

fn processor_time(process: u32) -> Duration {
    let status = std::fs::read_to_string(format!("/proc/{process}/stat")).unwrap_or_default();
    let numbers = status.rsplit(')').next().unwrap();
    Duration::from_millis(numbers.split_whitespace().skip(11).take(2).filter_map(|n| n.parse::<u64>().ok()).sum::<u64>() * 10)
}

fn said(mut running: Running, program: &str) -> String {
    let child = &mut running.0;
    let (mut worked, mut from) = (Duration::ZERO, Instant::now());
    while child.try_wait().unwrap().is_none() {
        let now = processor_time(child.id());
        if now >= worked + LEAST {
            (worked, from) = (now, Instant::now());
        }
        if now > LONGEST || from.elapsed() > LONGEST {
            child.kill().unwrap();
            let mut text = String::new();
            child.stdout.take().unwrap().read_to_string(&mut text).unwrap();
            panic!("{program} does not end; it said\n{text}");
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    let mut text = String::new();
    child.stdout.take().unwrap().read_to_string(&mut text).unwrap();
    child.stderr.take().unwrap().read_to_string(&mut text).unwrap();
    text
}

#[test]
fn programs_without_a_system_run_on_their_own() {
    let programs: Vec<PathBuf> = cases("tests/bare", "dream", true);
    assert!(programs.len() >= 8);
    let machines: Vec<_> = MACHINES.into_iter().filter(|m| is_there(m.0)).collect();
    std::thread::scope(|s| {
        for program in &programs {
            let machines = &machines;
            s.spawn(move || {
                let relative = program.strip_prefix(repository()).unwrap().to_str().unwrap();
                let wanted = std::fs::read_to_string(program.with_extension("expect")).unwrap();
                for (machine, suffix) in machines {
                    for options in [&["--debug"][..], &["--release"], &["--small"]] {
                        let image = built(relative, machine, suffix, options);
                        let text = said(started(machine, &image, &[]), relative);
                        std::fs::remove_file(&image).unwrap();
                        let same = text.lines().zip(wanted.lines()).all(|(a, b)| a == b || b.strip_suffix("...").is_some_and(|b| a.starts_with(b))) && text.lines().count() == wanted.lines().count();
                        assert!(same, "{relative} {options:?} for {machine} said\n{text}\ninstead of\n{wanted}");
                    }
                }
            });
        }
    });
}

const HERE: [u8; 6] = [2, 0, 0, 0, 0, 9];

fn sum(bytes: &[u8]) -> u16 {
    let mut s: u32 = bytes.chunks(2).map(|p| (p[0] as u32) << 8 | p.get(1).copied().unwrap_or(0) as u32).sum();
    while s > 0xffff {
        s = (s & 0xffff) + (s >> 16);
    }
    !(s as u16)
}

fn packet(to: &[u8], kind: u8, body: &[u8]) -> Vec<u8> {
    let mut ip = vec![0x45, 0, 0, 0, 0, 1, 0, 0, 64, kind, 0, 0, 10, 0, 0, 1, 10, 0, 0, 2];
    ip[2..4].copy_from_slice(&((20 + body.len()) as u16).to_be_bytes());
    let s = sum(&ip);
    ip[10..12].copy_from_slice(&s.to_be_bytes());
    [to, &HERE, &[8, 0], &ip, body].concat()
}

fn asked(socket: &UdpSocket, question: &[u8], kind: impl Fn(&[u8]) -> bool) -> Vec<u8> {
    let from = Instant::now();
    let mut into = [0; 2048];
    while from.elapsed() < LONGEST {
        let _ = socket.send(question);
        match socket.recv(&mut into) {
            Ok(n) if into[..6] == HERE && kind(&into[..n]) => return into[..n].to_vec(),
            Ok(_) => {}
            Err(e) => assert!(matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut | ErrorKind::ConnectionRefused), "{e}"),
        }
    }
    panic!("the kernel does not answer");
}

fn the_kernel_answers(machine: &str, suffix: &str, options: &[&str]) {
    let image = built("examples/kernel/main.dream", machine, suffix, options);
    let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
    let theirs = UdpSocket::bind("127.0.0.1:0").unwrap().local_addr().unwrap();
    socket.set_read_timeout(Some(Duration::from_millis(50))).unwrap();
    socket.connect(theirs).unwrap();
    let net = format!("socket,id=net,udp={},localaddr={theirs}", socket.local_addr().unwrap());
    let card = if machine == "aarch64" { "virtio-net-device,netdev=net" } else { "virtio-net-pci,netdev=net" };
    let child = started(machine, &image, &["-global", "virtio-mmio.force-legacy=false", "-netdev", &net, "-device", card]);
    let arp = [&[255; 6][..], &HERE, &[8, 6, 0, 1, 8, 0, 6, 4, 0, 1], &HERE, &[10, 0, 0, 1], &[0; 6], &[10, 0, 0, 2]].concat();
    let answer = asked(&socket, &arp, |a| a[12..14] == [8, 6]);
    assert_eq!((answer.len(), answer[21]), (42, 2));
    let mac = answer[22..28].to_vec();
    let mut ping = [&[8, 0, 0, 0, 0, 7, 0, 1][..], b"who is there?"].concat();
    let s = sum(&ping);
    ping[2..4].copy_from_slice(&s.to_be_bytes());
    let answer = asked(&socket, &packet(&mac, 1, &ping), |a| a[12..14] == [8, 0] && a[23] == 1);
    assert_eq!((answer[34], sum(&answer[14..34]), sum(&answer[34..]), &answer[42..]), (0, 0, 0, &ping[8..]));
    let stop = [&[0, 7, 0, 8, 0, 12, 0, 0][..], b"stop"].concat();
    let answer = asked(&socket, &packet(&mac, 17, &stop), |a| a[12..14] == [8, 0] && a[23] == 17);
    assert_eq!((&answer[34..38], &answer[42..]), (&[0, 8, 0, 7][..], &b"stop"[..]));
    let text = said(child, "examples/kernel");
    let mut lines: Vec<&str> = text.lines().collect();
    lines.sort_unstable();
    let wanted = std::fs::read_to_string(repository().join("tests/bare/kernel.text")).unwrap().replace("MACHINE", if machine == "aarch64" { "ARM" } else { "x86" });
    let mut wanted: Vec<&str> = wanted.lines().collect();
    wanted.sort_unstable();
    assert_eq!(lines, wanted, "examples/kernel for {machine} {options:?} said\n{text}");
    std::fs::remove_file(image).unwrap();
}

#[test]
fn the_kernel_of_the_examples_answers_the_network() {
    std::thread::scope(|s| {
        for (machine, suffix) in MACHINES.into_iter().filter(|m| is_there(m.0)) {
            s.spawn(move || ["--debug", "--release"].iter().for_each(|o| the_kernel_answers(machine, suffix, &[o])));
        }
    });
}

#[test]
fn a_function_without_vectors_says_when_it_needs_them() {
    let program = scratch().join("needs_vectors.dream");
    std::fs::write(&program, "@without_vectors\n@noinline\nfn half(n: usize) -> f64 { n as f64 * 0.5 }\n\nfn main(args: [str])\n    needs Out\n{\n    Out.println(\"{half(args.len)}\")\n}\n").unwrap();
    for target in ["x86_64-linux", "aarch64-linux"] {
        let output = scratch().join(format!("needs_vectors-{target}"));
        let build = |mode| compiler(&["build", program.to_str().unwrap(), mode, "--no-cache", "--target", target, "-o", output.to_str().unwrap()]);
        let ran = build("--release");
        assert!(ran.exit != 0 && ran.stderr.contains("half` is `@without_vectors`, but it works with floating point numbers"), "{}", ran.stderr);
        assert_eq!(build("--debug").exit, 0);
    }
}
