pub struct Part {
    pub name: [u8; 4],
    pub data: Vec<u8>,
}

const TURNS: [u32; 16] = [7, 12, 17, 22, 5, 9, 14, 20, 4, 11, 16, 23, 6, 10, 15, 21];

fn mixed(state: &mut [u32; 4], block: &[u32; 16]) {
    let [mut a, mut b, mut c, mut d] = *state;
    for i in 0..64u32 {
        let (f, g) = match i / 16 {
            0 => (b & c | !b & d, i),
            1 => (d & b | !d & c, (5 * i + 1) % 16),
            2 => (b ^ c ^ d, (3 * i + 5) % 16),
            _ => (c ^ (b | !d), 7 * i % 16),
        };
        let k = ((i as f64 + 1.0).sin().abs() * 4294967296.0) as u32;
        let sum = a.wrapping_add(f).wrapping_add(k).wrapping_add(block[g as usize]);
        (a, d, c, b) = (d, c, b, b.wrapping_add(sum.rotate_left(TURNS[(i / 16 * 4 + i % 4) as usize])));
    }
    for (s, x) in state.iter_mut().zip([a, b, c, d]) {
        *s = s.wrapping_add(x);
    }
}

fn words(bytes: &[u8]) -> [u32; 16] {
    std::array::from_fn(|k| u32::from_le_bytes(bytes[k * 4..k * 4 + 4].try_into().unwrap()))
}

pub fn seal(bytes: &[u8]) -> [u8; 16] {
    let mut state = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476];
    let (whole, rest) = bytes.split_at(bytes.len() / 64 * 64);
    whole.chunks(64).for_each(|b| mixed(&mut state, &words(b)));
    let (bits, last) = ((bytes.len() as u32) << 3, (bytes.len() as u32) << 1 | 1);
    let mut end = vec![];
    if rest.len() < 56 {
        end.extend(bits.to_le_bytes());
        end.extend(rest);
        end.push(0x80);
        end.resize(60, 0);
    } else {
        end.extend(rest);
        end.push(0x80);
        end.resize(64, 0);
        end.extend(bits.to_le_bytes());
        end.resize(124, 0);
    }
    end.extend(last.to_le_bytes());
    end.chunks(64).for_each(|b| mixed(&mut state, &words(b)));
    let mut out = [0; 16];
    out.chunks_mut(4).zip(state).for_each(|(o, s)| o.copy_from_slice(&s.to_le_bytes()));
    out
}

pub fn container(parts: &[Part]) -> Vec<u8> {
    let head = 32 + parts.len() * 4;
    let size = head + parts.iter().map(|p| 8 + p.data.len()).sum::<usize>();
    let mut out = b"DXBC".to_vec();
    out.extend([0; 16]);
    for w in [1, size as u32, parts.len() as u32] {
        out.extend(w.to_le_bytes());
    }
    let mut at = head;
    for p in parts {
        out.extend((at as u32).to_le_bytes());
        at += 8 + p.data.len();
    }
    for p in parts {
        debug_assert!(p.data.len() % 4 == 0);
        out.extend(p.name);
        out.extend((p.data.len() as u32).to_le_bytes());
        out.extend(&p.data);
    }
    let own = seal(&out[20..]);
    out[4..20].copy_from_slice(&own);
    out
}
