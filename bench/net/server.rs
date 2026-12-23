use std::collections::HashMap;
use std::io::{ErrorKind, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::fd::AsRawFd;
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg_attr(target_arch = "x86_64", repr(C, packed))]
#[cfg_attr(not(target_arch = "x86_64"), repr(C))]
#[derive(Clone, Copy)]
struct Event { events: u32, data: u64 }

unsafe extern "C" {
    fn epoll_create1(flags: i32) -> i32;
    fn epoll_ctl(ep: i32, op: i32, fd: i32, event: *mut Event) -> i32;
    fn epoll_wait(ep: i32, events: *mut Event, most: i32, timeout: i32) -> i32;
}

struct Connection { socket: TcpStream, have: usize, buffer: Vec<u8> }

struct Date { at: u64, text: String }

impl Date {
    fn now(&mut self) -> &str {
        let at = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs();
        if at != self.at {
            self.at = at;
            let days = (at / 86400) as i64;
            let z = days + 719468;
            let era = z / 146097;
            let doe = z - era * 146097;
            let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
            let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
            let mp = (5 * doy + 2) / 153;
            let (day, month) = (doy - (153 * mp + 2) / 5 + 1, if mp < 10 { mp + 3 } else { mp - 9 });
            let year = yoe + era * 400 + (month <= 2) as i64;
            let names = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
            let week = ["Thu", "Fri", "Sat", "Sun", "Mon", "Tue", "Wed"];
            self.text = format!("{}, {day:02} {} {year} {:02}:{:02}:{:02} GMT", week[(days % 7) as usize], names[month as usize - 1], at / 3600 % 24, at / 60 % 60, at % 60);
        }
        &self.text
    }
}

fn parse(bytes: &[u8]) -> Result<Option<(usize, bool)>, ()> {
    let Some(end) = bytes.windows(4).position(|w| w == b"\r\n\r\n") else { return Ok(None) };
    let mut lines = bytes[..end].split(|&b| b == b'\n').map(|l| l.strip_suffix(b"\r").unwrap_or(l));
    let mut words = lines.next().ok_or(())?.split(|&b| b == b' ');
    let (_, target, version) = (words.next().ok_or(())?, words.next().ok_or(())?, words.next().ok_or(())?);
    if version != b"HTTP/1.1" { return Err(()) }
    for line in lines { if !line.contains(&b':') { return Err(()) } }
    Ok(Some((end + 4, target == b"/plaintext")))
}

fn serve(c: &mut Connection, out: &mut Vec<u8>, date: &mut Date, echo: bool) -> bool {
    loop {
        let space = c.buffer.len() - c.have;
        let n = match c.socket.read(&mut c.buffer[c.have..]) {
            Ok(0) => return false,
            Ok(n) => n,
            Err(e) if e.kind() == ErrorKind::WouldBlock => return true,
            Err(_) => return false,
        };
        out.clear();
        if echo {
            out.extend_from_slice(&c.buffer[..n]);
        } else {
            c.have += n;
            let mut at = 0;
            loop {
                match parse(&c.buffer[at..c.have]) {
                    Err(()) => return false,
                    Ok(None) => break,
                    Ok(Some((used, found))) => {
                        at += used;
                        let (status, body) = if found { ("200 OK", "Hello, World!") } else { ("404 Not Found", "not found") };
                        write!(out, "HTTP/1.1 {status}\r\nContent-Type: text/plain\r\nContent-Length: {}\r\nDate: {}\r\n\r\n{body}", body.len(), date.now()).unwrap();
                    }
                }
            }
            c.buffer.copy_within(at..c.have, 0);
            c.have -= at;
        }
        if !out.is_empty() && c.socket.write_all(out).is_err() { return false }
        if n < space { return true }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let port: u16 = args[1].parse().unwrap();
    let echo = args.get(2).is_some_and(|a| a == "echo");
    let listener = TcpListener::bind(("127.0.0.1", port)).unwrap();
    listener.set_nonblocking(true).unwrap();
    let ep = unsafe { epoll_create1(0) };
    let watch = |fd: i32, events: u32| unsafe { epoll_ctl(ep, 1, fd, &mut Event { events, data: fd as u64 }) };
    watch(listener.as_raw_fd(), 1);
    let mut connections: HashMap<i32, Connection> = HashMap::new();
    let mut events = [Event { events: 0, data: 0 }; 256];
    let (mut out, mut date) = (Vec::with_capacity(1 << 17), Date { at: 0, text: String::new() });
    loop {
        let n = unsafe { epoll_wait(ep, events.as_mut_ptr(), 256, -1) };
        for e in &events[..n.max(0) as usize] {
            let fd = e.data as i32;
            if fd == listener.as_raw_fd() {
                while let Ok((socket, _)) = listener.accept() {
                    socket.set_nonblocking(true).unwrap();
                    socket.set_nodelay(true).unwrap();
                    let fd = socket.as_raw_fd();
                    connections.insert(fd, Connection { socket, have: 0, buffer: vec![0; 16384] });
                    watch(fd, 1 | 0x2000 | 1 << 31);
                }
            } else if let Some(c) = connections.get_mut(&fd) {
                if !serve(c, &mut out, &mut date, echo) { connections.remove(&fd); }
            }
        }
    }
}
