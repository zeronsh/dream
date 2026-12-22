unsafe extern "C" {
    fn syscall(number: i64, ...) -> i64;
}

pub fn really(number: i64, a: [i64; 4]) -> i64 {
    let r = unsafe { syscall(number, a[0], a[1], a[2], a[3]) };
    if r < 0 { -(std::io::Error::last_os_error().raw_os_error().unwrap_or(5) as i64) } else { r }
}
