pub use machine::{features, model};

#[cfg(target_arch = "x86_64")]
mod machine {
    use crate::features::{Features, LEAVES, Leaf};
    use std::arch::x86_64::{__cpuid as id, __cpuid_count as sub};

    const OSXSAVE: u32 = 27;

    pub fn model() -> &'static str {
        let v = id(0);
        let vendor = [v.ebx, v.edx, v.ecx].map(u32::to_le_bytes).concat();
        super::named(&vendor, id(1).eax)
    }
    pub fn features() -> Features {
        let (highest, highest_amd) = (id(0).eax, id(0x8000_0000).eax);
        let basic = id(1).ecx;
        let mut words = [0u32; LEAVES];
        words[Leaf::Basic as usize] = basic;
        if highest >= 7 {
            let l = sub(7, 0);
            words[1..4].copy_from_slice(&[l.ebx, l.ecx, l.edx]);
            if l.eax >= 1 {
                words[Leaf::Extended1 as usize] = sub(7, 1).eax;
            }
        }
        if highest_amd >= 0x8000_0001 {
            words[Leaf::Amd as usize] = id(0x8000_0001).ecx;
        }
        let state = if basic >> OSXSAVE & 1 != 0 { saved_state() } else { 0 };
        Features::from_words(words, state)
    }
    fn saved_state() -> u32 {
        let low: u32;
        unsafe { std::arch::asm!("xgetbv", in("ecx") 0, out("eax") low, out("edx") _, options(nomem, nostack, preserves_flags)) };
        low
    }
}

#[cfg(not(target_arch = "x86_64"))]
mod machine {
    use crate::features::Features;

    pub fn model() -> &'static str {
        super::named(&[], 0)
    }
    pub fn features() -> Features {
        Features::NONE
    }
}

pub fn named(vendor: &[u8], signature: u32) -> &'static str {
    let base = signature >> 8 & 15;
    let family = if base == 15 { base + (signature >> 20 & 255) } else { base };
    let model = signature >> 4 & 15 | (signature >> 16 & 15) << 4;
    let stepping = signature & 15;
    match (vendor, family, model) {
        (b"AuthenticAMD", 0x19, 0x10..=0x1f | 0x60..=0x7f | 0xa0..=0xaf) => "znver4",
        (b"AuthenticAMD", 0x19, _) => "znver3",
        (b"AuthenticAMD", 0x1a, _) => "znver5",
        (b"GenuineIntel", 6, 0x55) if stepping >= 5 => "cascadelake",
        (b"GenuineIntel", 6, 0x4e | 0x5e | 0x55 | 0x8e | 0x9e | 0xa5 | 0xa6) => "skylake",
        (b"GenuineIntel", 6, 0x97 | 0x9a | 0xb7 | 0xba | 0xbf) => "alderlake",
        (b"GenuineIntel", 6, 0x8f | 0xcf) => "sapphirerapids",
        _ => "x86-64-v3",
    }
}
