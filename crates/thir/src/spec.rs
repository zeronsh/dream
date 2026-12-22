pub fn format_spec(s: &str) -> Option<u64> {
    let c: Vec<char> = s.chars().collect();
    let align = |c: Option<&char>| c.and_then(|c| "<>^".find(*c)).map(|i| i as u64 + 1);
    let mut i = 0;
    let mut bits = ' ' as u64;
    if let Some(a) = align(c.get(1)) {
        bits = c[0] as u64 | a << 21;
        i = 2;
    } else if let Some(a) = align(c.first()) {
        bits |= a << 21;
        i = 1;
    }
    let mut flag = |ch: char, bit: u32| {
        if c.get(i) == Some(&ch) {
            bits |= 1 << bit;
            i += 1;
        }
    };
    flag('+', 23);
    flag('#', 24);
    flag('0', 25);
    let mut number = |max: u64| {
        let start = i;
        let mut n = 0u64;
        while let Some(d) = c.get(i).and_then(|c| c.to_digit(10)) {
            n = (n * 10 + d as u64).min(max + 1);
            i += 1;
        }
        if n > max { None } else { Some((n, i > start)) }
    };
    bits |= number(0xffff)?.0 << 34;
    if c.get(i) == Some(&'.') {
        i += 1;
        let mut j = i;
        let mut n = 0u64;
        while let Some(d) = c.get(j).and_then(|c| c.to_digit(10)) {
            n = (n * 10 + d as u64).min(1 << 14);
            j += 1;
        }
        if j == i || n + 1 >= 1 << 14 {
            return None;
        }
        bits |= (n + 1) << 50;
        i = j;
    }
    if let Some(k) = c.get(i).filter(|k| "xXboe?".contains(**k)) {
        bits |= (*k as u64) << 26;
        i += 1;
    }
    (i == c.len()).then_some(bits)
}

pub fn spec_is_debug(bits: u64) -> bool {
    bits >> 26 & 0xff == b'?' as u64
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn specs() {
        let sp = ' ' as u64;
        assert_eq!(format_spec(""), Some(sp));
        assert_eq!(format_spec("08x"), Some(sp | 1 << 25 | (b'x' as u64) << 26 | 8 << 34));
        assert_eq!(format_spec(".3"), Some(sp | 4 << 50));
        assert_eq!(format_spec(">10"), Some(sp | 2 << 21 | 10 << 34));
        assert_eq!(format_spec("*^+#7.0e"), Some('*' as u64 | 3 << 21 | 3 << 23 | 7 << 34 | 1 << 50 | (b'e' as u64) << 26));
        assert!(spec_is_debug(format_spec("?").unwrap()));
        for bad in ["q", "8.", "99999", "x8"] {
            assert_eq!(format_spec(bad), None, "{bad}");
        }
    }
}
