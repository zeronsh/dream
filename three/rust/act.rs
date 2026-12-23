struct App { count: i64, last: i64, shown: [i64; 64] }
enum Act { Add(i64), Show(usize), Last(i64), Swap(usize, usize) }
struct Button { act: Act }
fn carry_out(app: &mut App, act: &Act) {
    match *act {
        Act::Add(n) => app.count += n,
        Act::Show(i) => app.shown[i & 63] += 1,
        Act::Last(n) => app.last = n ^ app.count,
        Act::Swap(a, b) => app.shown.swap(a & 63, b & 63),
    }
}
fn main() {
    let mut app = App { count: 0, last: 0, shown: [0; 64] };
    let mut all: Vec<Button> = vec![];
    for i in 0..1024usize {
        all.push(Button { act: match i * 7 % 4 { 0 => Act::Add(i as i64), 1 => Act::Show(i), 2 => Act::Last(i as i64), _ => Act::Swap(i, i * 3) } });
    }
    for _ in 0..100_000 { for b in &all { carry_out(&mut app, &b.act); } }
    println!("{} {} {}", app.count, app.last, app.shown[5]);
}
