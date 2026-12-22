fn flips(start: &[u8; 16]) -> u32 {
    let mut p = *start;
    let mut count = 0;
    loop {
        let first = p[0] as usize;
        if first == 0 {
            return count;
        }
        let (mut lo, mut hi) = (0, first);
        while lo < hi {
            p.swap(lo, hi);
            lo += 1;
            hi -= 1;
        }
        count += 1;
    }
}

fn main() {
    let n = std::env::args().nth(1).map_or(10, |a| a.parse::<usize>().unwrap());
    let mut perm = [0u8; 16];
    for i in 0..n {
        perm[i] = i as u8;
    }
    let mut count = [0usize; 16];
    let (mut most, mut checksum, mut index) = (0u32, 0i64, 0u32);
    let mut r = n;
    loop {
        while r > 1 {
            count[r - 1] = r;
            r -= 1;
        }
        let f = flips(&perm);
        most = most.max(f);
        checksum += if index % 2 == 0 { f as i64 } else { -(f as i64) };
        index += 1;
        loop {
            if r == n {
                println!("{checksum}\nPfannkuchen({n}) = {most}");
                return;
            }
            let first = perm[0];
            for i in 0..r {
                perm[i] = perm[i + 1];
            }
            perm[r] = first;
            count[r] -= 1;
            if count[r] > 0 {
                break;
            }
            r += 1;
        }
    }
}
