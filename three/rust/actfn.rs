struct App { count: i64, last: i64, shown: [i64; 64] }
struct Button { act: Box<dyn Fn(&mut App)> }
fn main() {
    let mut app = App { count: 0, last: 0, shown: [0; 64] };
    let mut all: Vec<Button> = vec![];
    for i in 0..1024usize {
        let n = i as i64;
        all.push(Button { act: match i * 7 % 4 {
            0 => Box::new(move |app: &mut App| app.count += n),
            1 => Box::new(move |app: &mut App| app.shown[i & 63] += 1),
            2 => Box::new(move |app: &mut App| app.last = n ^ app.count),
            _ => Box::new(move |app: &mut App| { let (a, b) = (i & 63, i * 3 & 63); app.shown.swap(a, b); }),
        } });
    }
    for _ in 0..100_000 { for b in &all { (b.act)(&mut app); } }
    println!("{} {} {}", app.count, app.last, app.shown[5]);
}
