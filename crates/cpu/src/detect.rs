pub use machine::{BASELINE, features, model};

#[cfg(target_arch = "x86_64")]
mod machine {
    use crate::features::{Features, LEAVES, Leaf};
    use std::arch::x86_64::{__cpuid as id, __cpuid_count as sub};

    pub const BASELINE: &str = "x86-64-v3";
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

#[cfg(target_arch = "aarch64")]
mod machine {
    use crate::features::{Feature, Features};
    use std::arch::is_aarch64_feature_detected as has;

    pub const BASELINE: &str = crate::ARMV8;

    pub fn model() -> &'static str {
        if cfg!(target_os = "macos") { crate::APPLE_M1 } else { super::named_by_linux(&std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default()) }
    }
    pub fn features() -> Features {
        let found = [
            (Feature::ArmAes, has!("aes")),
            (Feature::Sha2, has!("sha2")),
            (Feature::Crc32, has!("crc")),
            (Feature::Lse, has!("lse")),
            (Feature::ArmFp16, has!("fp16")),
            (Feature::Rdm, has!("rdm")),
            (Feature::Rcpc, has!("rcpc")),
            (Feature::DotProd, has!("dotprod")),
            (Feature::Sha3, has!("sha3")),
        ];
        found.iter().filter(|f| f.1).fold(Features::NONE, |all, f| all.union(Features::of(&[f.0])))
    }
}

#[cfg(target_arch = "riscv64")]
mod machine {
    use crate::features::Features;

    pub const BASELINE: &str = crate::RV64GC;
    const PROBE: i64 = 258;
    const EXTENSIONS: i64 = 4;

    pub fn model() -> &'static str {
        crate::RVA23
    }
    pub fn features() -> Features {
        let mut asked = [EXTENSIONS, 0];
        let answer: i64;
        unsafe {
            std::arch::asm!("ecall", in("a7") PROBE, inlateout("a0") asked.as_mut_ptr() as i64 => answer, in("a1") 1, in("a2") 0, in("a3") 0, in("a4") 0, options(nostack));
        }
        if answer == 0 && asked[0] == EXTENSIONS { Features::from_probe(asked[1] as u64) } else { Features::NONE }
    }
}

#[cfg(any(test, target_arch = "aarch64"))]
pub fn named_by_linux(cpuinfo: &str) -> &'static str {
    let all = |what: &str| cpuinfo.lines().filter_map(|l| l.split_once(':').filter(|(key, _)| key.trim() == what).map(|(_, value)| value.trim().to_owned())).collect::<Vec<_>>();
    let (makers, mut parts) = (all("CPU implementer"), all("CPU part"));
    parts.dedup();
    if makers.iter().any(|m| m != "0x41") || parts.len() != 1 {
        return crate::ARMV8;
    }
    match parts[0].as_str() {
        "0xd08" => "cortex-a72",
        "0xd0b" => "cortex-a76",
        "0xd0c" => "neoverse-n1",
        "0xd40" => "neoverse-v1",
        "0xd4f" => "neoverse-v2",
        _ => crate::ARMV8,
    }
}

#[cfg(any(test, target_arch = "x86_64"))]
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
        (b"GenuineIntel", 6, 0x6a | 0x6c | 0x7d | 0x7e | 0x8c | 0x8d | 0xa7) => "icelake",
        (b"GenuineIntel", 6, 0x8f | 0xcf) => "sapphirerapids",
        _ => "x86-64-v3",
    }
}
