fn escapes(cr: f64, ci: f64, most: u32) -> u32 {
    let (mut zr, mut zi) = (0.0, 0.0);
    for i in 0..most {
        let (rr, ii) = (zr * zr, zi * zi);
        if rr + ii > 4.0 {
            return i;
        }
        zi = 2.0 * zr * zi + ci;
        zr = rr - ii + cr;
    }
    most
}

fn main() {
    let n = std::env::args().nth(1).map_or(1200, |a| a.parse::<u32>().unwrap());
    let scale = 2.0 / n as f64;
    let (mut inside, mut total) = (0u32, 0u64);
    for y in 0..n {
        let ci = y as f64 * scale - 1.0;
        for x in 0..n {
            let steps = escapes(x as f64 * scale - 1.5, ci, 100);
            if steps == 100 {
                inside += 1;
            }
            total += steps as u64;
        }
    }
    println!("{inside} {total}");
}
