use std::ffi::{c_char, CString};
#[repr(C)] #[derive(Clone, Copy, PartialEq, Debug)] struct Point { x: f64, y: f64 }
#[link(name = "shapes")]
unsafe extern "C" {
    safe fn add(a: i32, b: i32) -> i32;
    fn middle(a: Point, b: *const Point) -> Point;
    fn apply(f: extern "C" fn(i32) -> i32, times: i32, start: i32) -> i32;
    fn concat(a: *const c_char, b: *const c_char, out: *mut u8, room: usize) -> i32;
}
extern "C" fn next(v: i32) -> i32 { add(v, 1) }
fn main() {
    let p = unsafe { middle(Point { x: 0.0, y: 2.0 }, &Point { x: 4.0, y: 8.0 }) };
    assert_eq!(p, Point { x: 2.0, y: 5.0 });
    std::thread::scope(|s| for i in 0..32 { s.spawn(move || for _ in 0..2000 {
        let (a, b) = (CString::new(format!("r{i}")).unwrap(), CString::new("x").unwrap());
        let mut room = [0u8; 32];
        let n = unsafe { concat(a.as_ptr(), b.as_ptr(), room.as_mut_ptr(), 32) } as usize;
        assert_eq!(&room[..n], format!("r{i}-x").as_bytes());
        assert_eq!(unsafe { apply(next, 100, 0) }, 100);
    }); });
    println!("rust ok");
}
