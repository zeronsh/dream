const fn crc_tables() -> [[u32; 256]; 8] {
    let mut t = [[0; 256]; 8];
    let mut i = 0;
    while i < 256 {
        let mut c = i as u32;
        let mut k = 0;
        while k < 8 {
            c = if c & 1 != 0 { c >> 1 ^ 0xedb88320 } else { c >> 1 };
            k += 1;
        }
        t[0][i] = c;
        i += 1;
    }
    i = 0;
    while i < 256 {
        let mut k = 1;
        while k < 8 {
            t[k][i] = t[k - 1][i] >> 8 ^ t[0][(t[k - 1][i] & 255) as usize];
            k += 1;
        }
        i += 1;
    }
    t
}

static T: [[u32; 256]; 8] = crc_tables();

fn crc32(data: &[u8]) -> u32 {
    let mut c = 0xffffffffu32;
    let (words, rest) = data.as_chunks::<8>();
    for w in words {
        let a = c ^ u32::from_le_bytes([w[0], w[1], w[2], w[3]]);
        c = T[7][(a & 255) as usize]
            ^ T[6][(a >> 8 & 255) as usize]
            ^ T[5][(a >> 16 & 255) as usize]
            ^ T[4][(a >> 24) as usize]
            ^ T[3][w[4] as usize]
            ^ T[2][w[5] as usize]
            ^ T[1][w[6] as usize]
            ^ T[0][w[7] as usize];
    }
    for b in rest {
        c = T[0][((c ^ *b as u32) & 255) as usize] ^ c >> 8;
    }
    !c
}

fn main() {
    let size = std::env::args().nth(1).map_or(200000000, |a| a.parse::<usize>().unwrap());
    let data: Vec<u8> = (0..size).map(|i| (i.wrapping_mul(31).wrapping_add(i >> 8)) as u8).collect();
    println!("{:08x}", crc32(&data));
}
