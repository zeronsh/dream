use std::cmp::Ordering;

pub fn from_f64(x: f64) -> u16 {
    let sign = (x.to_bits() >> 48) as u16 & 0x8000;
    let a = x.abs();
    let bits = if a.is_nan() {
        0x7e00 | (x.to_bits() >> 42) as u16 & 0x3ff
    } else if a >= 65520.0 {
        0x7c00
    } else if a < f64::from_bits(1009 << 52) {
        (a * f64::from_bits(1047 << 52)).round_ties_even() as u16
    } else {
        let e = (a.to_bits() >> 52) as i64 - 1023;
        let whole = (a * f64::from_bits(((1033 - e) as u64) << 52)).round_ties_even() as u16;
        (((e + 14) as u16) << 10) + whole
    };
    sign | bits
}
pub fn to_f64(h: u16) -> f64 {
    let (e, m) = ((h >> 10 & 31) as u64, (h & 0x3ff) as u64);
    let a = match e {
        31 => f64::from_bits(0x7ff << 52 | if m == 0 { 0 } else { 1 << 51 | m << 42 }),
        0 => m as f64 * f64::from_bits(999 << 52),
        _ => f64::from_bits((e + 1008) << 52 | m << 42),
    };
    if h >> 15 != 0 { -a } else { a }
}
pub fn nearest(x: f64) -> f64 {
    to_f64(from_f64(x))
}

pub fn is_between_two(x: f64) -> bool {
    let a = x.abs();
    if !(a > 0.0 && a < 65536.0) {
        return false;
    }
    let e = ((a.to_bits() >> 52) as i64 - 1023).max(-14);
    let twice = a * f64::from_bits(((1034 - e) as u64) << 52);
    twice.fract() == 0.0 && twice % 2.0 == 1.0
}

pub fn single_with_side(text: &str, double: f64, single: f32) -> f32 {
    if !is_between_two(double) {
        return single;
    }
    match against(text, double) {
        Ordering::Less => single.next_down(),
        Ordering::Equal => single,
        Ordering::Greater => single.next_up(),
    }
}
pub fn single_of(double: f64, noted: u32) -> f32 {
    if is_between_two(double) { double as f32 } else { f32::from_bits(noted) }
}
pub fn half_of(double: f64, noted: u32) -> u16 {
    from_f64(if is_between_two(double) { f32::from_bits(noted) as f64 } else { double })
}

fn against(text: &str, double: f64) -> Ordering {
    let (a, b) = (digits(text), digits(&format!("{double:.30}")));
    a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0))
}
fn digits(text: &str) -> (String, i64) {
    let (mantissa, exponent) = text.split_once(['e', 'E']).unwrap_or((text, "0"));
    let (whole, part) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let all = format!("{whole}{part}");
    let from_first = all.trim_start_matches('0');
    let point = whole.len() as i64 + exponent.parse::<i64>().unwrap_or(0) - (all.len() - from_first.len()) as i64;
    (from_first.trim_end_matches('0').to_string(), point)
}

pub fn shortest(h: u16) -> String {
    let v = to_f64(h);
    if !v.is_finite() || v == 0.0 {
        return format!("{v:e}");
    }
    let gives_it = |t: &String| t.parse().is_ok_and(|x: f64| from_f64(x) == h);
    (0..6)
        .find_map(|places| {
            let near = format!("{v:.places$e}");
            let (digits, exponent) = near.split_once('e')?;
            let step = 10f64.powi(exponent.parse::<i32>().ok()? - places as i32);
            let base = format!("{digits}e{exponent}").parse::<f64>().ok()?;
            let beside = [base - step, base + step].map(|x| format!("{x:.places$e}"));
            std::iter::once(near.clone()).chain(beside).find(gives_it)
        })
        .unwrap_or_else(|| format!("{v:e}"))
}

pub fn text(h: u16) -> String {
    let v = to_f64(h);
    if v.is_finite() { format!("{:?}", shortest(h).parse::<f64>().unwrap_or(v)) } else { format!("{v:?}") }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_half_comes_back() {
        for h in 0..=u16::MAX {
            let v = to_f64(h);
            if h & 0x7fff > 0x7c00 {
                assert!(v.is_nan());
                assert_eq!(from_f64(v), h | 0x200);
            } else {
                assert_eq!(from_f64(v), h);
                assert!(from_f64(shortest(h).parse().unwrap()) == h, "{h:x} {}", shortest(h));
            }
        }
    }

    #[test]
    fn a_number_between_two_halves_goes_to_the_nearer_and_a_middle_to_the_even_one() {
        for h in 0..0x7c00u16 {
            let (a, b) = (to_f64(h), if h == 0x7bff { 65536.0 } else { to_f64(h + 1) });
            let middle = (a + b) / 2.0;
            let even = h + (h & 1);
            for (x, wanted) in [(middle, even), (middle.next_down(), h), (middle.next_up(), h + 1), (a.next_up(), h), (b.next_down(), h + 1)] {
                assert_eq!(from_f64(x), wanted, "{x:e}");
                assert_eq!(from_f64(-x), wanted | 0x8000);
            }
            assert!(is_between_two(middle) && is_between_two(-middle) && !is_between_two(a) && !is_between_two(middle.next_up()));
        }
    }

    #[test]
    fn a_literal_is_rounded_once() {
        for (text, wanted) in [
            ("1.00048828125", 0x3c00),
            ("1.000488281250000000000000000000001", 0x3c01),
            ("1.000488281249999999999999999999999", 0x3c00),
            ("1.00146484375", 0x3c02),
            ("1.001464843749999999999999999999999", 0x3c01),
            ("0.0000000298023223876953125", 0),
            ("2.98023223876953125000000000001e-8", 1),
            ("65519.99999999999999999999999999", 0x7bff),
            ("65520", 0x7c00),
            ("0.1", 0x2e66),
        ] {
            let double: f64 = text.parse().unwrap();
            let noted = single_with_side(text, double, text.parse().unwrap()).to_bits();
            assert_eq!(half_of(double, noted), wanted, "{text}");
            assert_eq!(single_of(double, noted), text.parse::<f32>().unwrap(), "{text}");
        }
    }
}
