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

const STARTS_OVER: &str = "DREAM_TEST_STARTS_OVER";

fn start_over_while_another_leaves(pause: Duration) -> ! {
    let (tell, told) = mpsc::channel();
    std::thread::spawn(move || {
        let program = std::env::current_exe().unwrap();
        let restart = dream_base::system::Restart::new(&program, std::env::args_os(), &[(STARTS_OVER, "again".to_owned())]).unwrap();
        tell.send(()).unwrap();
        restart.now()
    });
    told.recv().unwrap();
    std::thread::sleep(pause);
    dream_base::system::leave(0)
}

#[test]
fn a_process_that_starts_over_while_a_thread_leaves_keeps_nobody_waiting() {
    const TURNS: u64 = 60;
    const LONGEST: Duration = Duration::from_secs(60);
    match std::env::var(STARTS_OVER).as_deref() {
        Ok("again") => dream_base::system::leave(0),
        Ok(micros) => start_over_while_another_leaves(Duration::from_micros(micros.parse().unwrap())),
        Err(_) => {}
    }
    for turn in 0..TURNS {
        let mut command = Command::new(std::env::current_exe().unwrap());
        command.args(["--exact", "a_process_that_starts_over_while_a_thread_leaves_keeps_nobody_waiting", "--nocapture"]).env(STARTS_OVER, (turn * turn * 5).to_string());
        let (tell, told) = mpsc::channel();
        std::thread::spawn(move || tell.send(command.stdin(Stdio::null()).output()));
        let output = told.recv_timeout(LONGEST).unwrap_or_else(|_| panic!("turn {turn}: a process that nobody lets run holds the output")).unwrap();
        assert!(output.status.success(), "turn {turn}: {output:?}");
    }
}
