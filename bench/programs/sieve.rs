fn primes(limit: usize) -> usize {
    let mut composite = vec![false; limit + 1];
    let mut count = 0;
    for i in 2..=limit {
        if composite[i] {
            continue;
        }
        count += 1;
        let mut k = i * i;
        while k <= limit {
            composite[k] = true;
            k += i;
        }
    }
    count
}

fn main() {
    let limit = std::env::args().nth(1).map_or(20000000, |a| a.parse::<usize>().unwrap());
    println!("{}", primes(limit));
}
