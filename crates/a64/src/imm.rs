pub fn logical(value: u64, bits: u32) -> Option<u32> {
    let value = if bits == 32 { value & 0xffff_ffff | value << 32 } else { value };
    if value == 0 || value == u64::MAX {
        return None;
    }
    let mut size = 64;
    while size > 2 {
        let half = size / 2;
        let mask = (1u64 << half) - 1;
        if value & mask != value >> half & mask {
            break;
        }
        size = half;
    }
    let mask = u64::MAX >> (64 - size);
    let element = value & mask;
    let start = if element & 1 == 0 {
        element.trailing_zeros()
    } else {
        let zeros = element ^ mask;
        64 - zeros.leading_zeros()
    };
    let turned = if start == 0 || start == size { element } else { (element >> start | element << (size - start)) & mask };
    if turned & (turned + 1) != 0 {
        return None;
    }
    let ones = turned.trailing_ones();
    let rotate = (size - start) & (size - 1);
    let sizes = if size == 64 { 0 } else { !(size * 2 - 1) & 0x3f };
    Some(((size == 64) as u32) << 12 | rotate << 6 | sizes | (ones - 1))
}

pub fn logical_value(field: u32, bits: u32) -> Option<u64> {
    let (n, rotate, sizes) = (field >> 12 & 1, field >> 6 & 63, field & 63);
    let len = 31u32.checked_sub((n << 6 | !sizes & 63).leading_zeros())?;
    if len == 0 || bits == 32 && n == 1 {
        return None;
    }
    let size = 1u32 << len;
    let (r, s) = (rotate & (size - 1), sizes & (size - 1));
    if s == size - 1 {
        return None;
    }
    let ones = (1u64 << (s + 1)) - 1;
    let mask = u64::MAX >> (64 - size);
    let mut value = if r == 0 { ones } else { (ones >> r | ones << (size - r)) & mask };
    let mut have = size;
    while have < 64 {
        value |= value << have;
        have *= 2;
    }
    Some(if bits == 32 { value & 0xffff_ffff } else { value })
}

pub fn arithmetic(value: u64) -> Option<u32> {
    if value < 1 << 12 {
        Some(value as u32)
    } else if value & 0xfff == 0 && value < 1 << 24 {
        Some(1 << 12 | (value >> 12) as u32)
    } else {
        None
    }
}

pub fn float64(bits: u64) -> Option<u32> {
    let sign = (bits >> 63) as u32;
    let exponent = bits >> 54 & 0x1ff;
    if bits & 0xffff_ffff_ffff != 0 || exponent != 0xff && exponent != 0x100 {
        return None;
    }
    Some(sign << 7 | (exponent == 0xff) as u32 * 0x40 | (bits >> 48) as u32 & 0x3f)
}
pub fn float32(bits: u32) -> Option<u32> {
    let sign = bits >> 31;
    let exponent = bits >> 25 & 0x3f;
    if bits & 0x7_ffff != 0 || exponent != 0x1f && exponent != 0x20 {
        return None;
    }
    Some(sign << 7 | (exponent == 0x1f) as u32 * 0x40 | bits >> 19 & 0x3f)
}
pub fn float_value(field: u32) -> f64 {
    let magnitude = (16 + (field & 15)) as f64 / 16.0;
    let exponent = if field >> 6 & 1 == 0 { (field >> 4 & 3) as i32 + 1 } else { (field >> 4 & 3) as i32 - 3 };
    let value = magnitude * 2f64.powi(exponent);
    if field >> 7 & 1 != 0 { -value } else { value }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Modified {
    pub invert: bool,
    pub mode: u32,
    pub byte: u8,
}
pub fn modified(lane: u64) -> Option<Modified> {
    let direct = |lane: u64| {
        let word = lane as u32;
        let found = |mode, byte| Some(Modified { invert: false, mode, byte });
        if lane.to_le_bytes().iter().all(|b| *b == lane as u8) {
            return found(0b1110, lane as u8);
        }
        if lane >> 32 != word as u64 {
            return None;
        }
        for k in 0..4 {
            if word & !(0xff << (8 * k)) == 0 {
                return found(k * 2, (word >> (8 * k)) as u8);
            }
        }
        if word >> 16 == word & 0xffff {
            for k in 0..2 {
                if word & 0xffff & !(0xff << (8 * k)) == 0 {
                    return found(0b1000 | k * 2, (word >> (8 * k)) as u8);
                }
            }
        }
        if word & 0xffff_00ff == 0xff {
            return found(0b1100, (word >> 8) as u8);
        }
        if word & 0xff00_ffff == 0xffff {
            return found(0b1101, (word >> 16) as u8);
        }
        None
    };
    if let Some(m) = direct(lane) {
        return Some(m);
    }
    if let Some(m) = direct(!lane) {
        return Some(Modified { invert: true, ..m });
    }
    if lane.to_le_bytes().iter().all(|b| *b == 0 || *b == 0xff) {
        let byte = lane.to_le_bytes().iter().enumerate().fold(0, |m, (i, b)| m | (b & 1) << i);
        return Some(Modified { invert: true, mode: 0b1110, byte });
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_logical_field_round_trips() {
        let mut found = std::collections::HashSet::new();
        for bits in [32, 64] {
            for field in 0..1 << 13 {
                let Some(value) = logical_value(field, bits) else { continue };
                let back = logical(value, bits).unwrap_or_else(|| panic!("{value:#x} has an encoding"));
                assert_eq!(logical_value(back, bits), Some(value));
                if bits == 64 {
                    found.insert(value);
                }
            }
        }
        assert_eq!(found.len(), 5334);
        let mut x = 1u64;
        for _ in 0..200_000 {
            x = x.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
            let value = if x & 1 == 0 { x } else { (x >> 48) * 0x0001_0001_0001_0001 };
            assert_eq!(logical(value, 64).is_some(), found.contains(&value));
        }
    }

    #[test]
    fn float_fields_round_trip() {
        for field in 0..256 {
            let value = float_value(field);
            assert_eq!(float64(value.to_bits()), Some(field));
            assert_eq!(float32((value as f32).to_bits()), Some(field));
        }
        assert_eq!(float64(0), None);
        assert_eq!(float64(0.1f64.to_bits()), None);
        assert_eq!(float64(1.1f64.to_bits()), None);
        assert_eq!(float32(1.1f32.to_bits()), None);
        assert_eq!(float32(64f32.to_bits()), None);
    }
}
