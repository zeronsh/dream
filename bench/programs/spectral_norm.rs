fn entry(i: usize, j: usize) -> f64 {
    1.0 / ((i + j) * (i + j + 1) / 2 + i + 1) as f64
}

fn times(x: &[f64], out: &mut [f64]) {
    for (i, o) in out.iter_mut().enumerate() {
        *o = x.iter().enumerate().map(|(j, x)| entry(i, j) * x).sum();
    }
}

fn times_transposed(x: &[f64], out: &mut [f64]) {
    for (i, o) in out.iter_mut().enumerate() {
        *o = x.iter().enumerate().map(|(j, x)| entry(j, i) * x).sum();
    }
}

fn main() {
    let n = std::env::args().nth(1).map_or(2000, |a| a.parse::<usize>().unwrap());
    let mut u = vec![1.0; n];
    let mut v = vec![0.0; n];
    let mut between = vec![0.0; n];
    for _ in 0..10 {
        times(&u, &mut between);
        times_transposed(&between, &mut v);
        times(&v, &mut between);
        times_transposed(&between, &mut u);
    }
    let uv: f64 = u.iter().zip(&v).map(|(a, b)| a * b).sum();
    let vv: f64 = v.iter().map(|a| a * a).sum();
    println!("{:.9}", (uv / vv).sqrt());
}
