fn filled(n: usize, seed: f64) -> Vec<f64> {
    let mut m = Vec::with_capacity(n * n);
    for i in 0..n {
        for j in 0..n {
            m.push(seed * (i as f64 - j as f64) * (i + j) as f64);
        }
    }
    m
}

fn multiply(a: &[f64], b: &[f64], c: &mut [f64], n: usize) {
    for i in 0..n {
        for k in 0..n {
            let x = a[i * n + k];
            for j in 0..n {
                c[i * n + j] += x * b[k * n + j];
            }
        }
    }
}

fn main() {
    let n = std::env::args().nth(1).map_or(500, |a| a.parse::<usize>().unwrap());
    let seed = 1.0 / n as f64 / n as f64;
    let (a, b) = (filled(n, seed), filled(n, seed));
    let mut c = vec![0.0; n * n];
    multiply(&a, &b, &mut c, n);
    let trace: f64 = (0..n).map(|i| c[i * n + i]).sum();
    println!("{:.9} {:.9}", c[n / 2 * n + n / 2], trace);
}
