use std::io::Read;
use std::path::Path;
use std::time::Duration;

pub fn wait_for_new_states(dir: &Path) {
    let files = ["store", ".dream/store"].iter().flat_map(|d| std::fs::read_dir(dir.join(d))).flatten().flatten().map(|e| e.path());
    files.filter(|p| p.extension().is_some_and(|x| x == "next")).for_each(|p| {
        if !cfg!(windows) {
            let Ok(file) = std::fs::File::open(&p) else { return };
            const LONGEST_FOR_A_WRITER_THAT_GIVES_WAY: Duration = Duration::from_secs(1200);
            let start = std::time::Instant::now();
            while file.try_lock().is_err() {
                assert!(start.elapsed() < LONGEST_FOR_A_WRITER_THAT_GIVES_WAY, "{} is still written", p.display());
                std::thread::sleep(Duration::from_millis(5));
            }
            return;
        }
        const ROUNDS_WITHOUT_A_WRITER: usize = 400;
        let mut free = 0;
        while free < ROUNDS_WITHOUT_A_WRITER
            && let Ok(mut file) = std::fs::File::open(&p)
        {
            free += file.read(&mut [0]).is_ok() as usize;
            drop(file);
            std::thread::sleep(Duration::from_millis(5));
        }
    });
}
