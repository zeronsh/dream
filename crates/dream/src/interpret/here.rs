unsafe extern "C" {
    fn syscall(number: i64, ...) -> i64;
}

pub fn really(number: i64, given: &[i64]) -> i64 {
    let mut a = [0; 6];
    a[..given.len()].copy_from_slice(given);
    let r = unsafe { syscall(number, a[0], a[1], a[2], a[3], a[4], a[5]) };
    if r < 0 { -(std::io::Error::last_os_error().raw_os_error().unwrap_or(5) as i64) } else { r }
}
