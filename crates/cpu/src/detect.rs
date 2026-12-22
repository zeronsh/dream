use std::arch::x86_64::__cpuid;

pub fn model() -> &'static str {
    let v = __cpuid(0);
    let vendor = [v.ebx, v.edx, v.ecx].map(u32::to_le_bytes).concat();
    let signature = __cpuid(1).eax;
    named(&vendor, signature)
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
