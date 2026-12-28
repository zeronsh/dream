use std::process::{Command, Stdio};
use std::sync::{Mutex, mpsc};
use std::time::{Duration, Instant};

const LEAVES: &str = "DREAM_TEST_LEAVES";
static HELD: Mutex<()> = Mutex::new(());

struct TakesTheLock;

impl Drop for TakesTheLock {
    fn drop(&mut self) {
        drop(HELD.lock());
    }
}

thread_local! {
    static LAST: TakesTheLock = const { TakesTheLock };
}

fn leave_while_another_holds_the_lock() -> ! {
    let (tell, told) = mpsc::channel();
    std::thread::spawn(move || {
        let _held = HELD.lock();
        tell.send(()).unwrap();
        loop {
            std::thread::park();
        }
    });
    told.recv().unwrap();
    LAST.with(|_| ());
    print!("the last words");
    dream_base::system::leave(7)
}

#[test]
fn a_process_leaves_although_a_thread_holds_a_lock() {
    if std::env::var_os(LEAVES).is_some() {
        leave_while_another_holds_the_lock();
    }
    let mut child = Command::new(std::env::current_exe().unwrap()).args(["--exact", "a_process_leaves_although_a_thread_holds_a_lock", "--nocapture"]).env(LEAVES, "1").stdout(Stdio::piped()).spawn().unwrap();
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if start.elapsed() > Duration::from_secs(600) {
            child.kill().unwrap();
            panic!("it never left");
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    let said = child.wait_with_output().unwrap().stdout;
    assert_eq!(status.code(), Some(7));
    assert!(String::from_utf8_lossy(&said).ends_with("the last words"));
}
