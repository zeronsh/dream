#[derive(Clone, Copy, PartialEq, Eq, Default, Hash)]
pub struct Features(pub u64);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Leaf {
    Basic,
    ExtendedB,
    ExtendedC,
    ExtendedD,
    Extended1,
    Amd,
    Arm,
    Riscv,
    Wasm,
}
pub const LEAVES: usize = 9;

macro_rules! features {
    ($($name:ident $text:literal $key:literal $leaf:ident $bit:literal;)*) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        #[repr(u8)]
        pub enum Feature { $($name),* }
        impl Feature {
            pub const ALL: &'static [Feature] = &[$(Feature::$name),*];
            pub fn name(self) -> &'static str { match self { $(Feature::$name => $text),* } }
            fn key(self) -> &'static str { match self { $(Feature::$name => $key),* } }
            pub fn place(self) -> (Leaf, u8) { match self { $(Feature::$name => (Leaf::$leaf, $bit)),* } }
        }
    };
}
features! {
    Sse3 "SSE3" "sse3" Basic 0;
    Ssse3 "SSSE3" "ssse3" Basic 9;
    Fma "FMA" "fma" Basic 12;
    Sse41 "SSE4.1" "sse41" Basic 19;
    Sse42 "SSE4.2" "sse42" Basic 20;
    Movbe "MOVBE" "movbe" Basic 22;
    Popcnt "POPCNT" "popcnt" Basic 23;
    Avx "AVX" "avx" Basic 28;
    F16c "F16C" "f16c" Basic 29;
    Bmi1 "BMI1" "bmi1" ExtendedB 3;
    Avx2 "AVX2" "avx2" ExtendedB 5;
    Bmi2 "BMI2" "bmi2" ExtendedB 8;
    Lzcnt "LZCNT" "lzcnt" Amd 5;
    Aes "AES" "aes" Basic 25;
    Pclmul "PCLMUL" "pclmul" Basic 1;
    Adx "ADX" "adx" ExtendedB 19;
    Sha "SHA" "sha" ExtendedB 29;
    Vaes "VAES" "vaes" ExtendedC 9;
    Vpclmul "VPCLMUL" "vpclmul" ExtendedC 10;
    Gfni "GFNI" "gfni" ExtendedC 8;
    AvxVnni "AVX-VNNI" "avxvnni" Extended1 4;
    Avx512f "AVX-512F" "avx512f" ExtendedB 16;
    Avx512dq "AVX-512DQ" "avx512dq" ExtendedB 17;
    Avx512cd "AVX-512CD" "avx512cd" ExtendedB 28;
    Avx512bw "AVX-512BW" "avx512bw" ExtendedB 30;
    Avx512vl "AVX-512VL" "avx512vl" ExtendedB 31;
    Ifma "AVX-512IFMA" "ifma" ExtendedB 21;
    Vbmi "AVX-512VBMI" "vbmi" ExtendedC 1;
    Vbmi2 "AVX-512VBMI2" "vbmi2" ExtendedC 6;
    Vnni "AVX-512VNNI" "vnni" ExtendedC 11;
    Bitalg "AVX-512BITALG" "bitalg" ExtendedC 12;
    Vpopcntdq "AVX-512VPOPCNTDQ" "vpopcntdq" ExtendedC 14;
    Fp16 "AVX-512FP16" "fp16" ExtendedD 23;
    Bf16 "AVX-512BF16" "bf16" Extended1 5;
    ArmAes "AES" "armaes" Arm 3;
    Sha2 "SHA-2" "sha2" Arm 6;
    Crc32 "CRC32" "crc32" Arm 7;
    Lse "LSE" "lse" Arm 8;
    ArmFp16 "FP16" "armfp16" Arm 10;
    Rdm "RDM" "rdm" Arm 12;
    Rcpc "RCPC" "rcpc" Arm 15;
    DotProd "DotProd" "dotprod" Arm 20;
    Sha3 "SHA-3" "sha3" Arm 17;
    Rvv "V" "rvv" Riscv 2;
    Zba "Zba" "zba" Riscv 3;
    Zbb "Zbb" "zbb" Riscv 4;
    Zbs "Zbs" "zbs" Riscv 5;
    Zvbb "Zvbb" "zvbb" Riscv 17;
    Zfa "Zfa" "zfa" Riscv 32;
    Zicond "Zicond" "zicond" Riscv 35;
    Zcb "Zcb" "zcb" Riscv 44;
    RelaxedSimd "relaxed SIMD" "relaxed" Wasm 0;
    WideArithmetic "wide arithmetic" "wide" Wasm 1;
    Cmpxchg16b "CMPXCHG16B" "cx16" Basic 13;
    Lahf "LAHF" "lahf" Amd 0;
}

const YMM_STATE: u32 = 0b110;
const ZMM_STATE: u32 = 0b1110_0110;

impl Features {
    pub const NONE: Features = Features(0);
    pub const fn of(fs: &[Feature]) -> Features {
        let (mut all, mut i) = (0, 0);
        while i < fs.len() {
            all |= 1 << fs[i] as u8;
            i += 1;
        }
        Features(all)
    }
    pub const V2: Features = Features::of(&[Feature::Sse3, Feature::Ssse3, Feature::Sse41, Feature::Sse42, Feature::Popcnt, Feature::Cmpxchg16b, Feature::Lahf]);
    pub const V3: Features = Features((1 << (Feature::Lzcnt as u8 + 1)) - 1);
    pub const V4: Features = Features(
        Features::V3.0 | Features::of(&[Feature::Avx512f, Feature::Avx512dq, Feature::Avx512cd, Feature::Avx512bw, Feature::Avx512vl]).0,
    );
    pub fn has(self, f: Feature) -> bool {
        self.0 >> f as u8 & 1 != 0
    }
    pub const fn union(self, o: Features) -> Features {
        Features(self.0 | o.0)
    }
    pub fn minus(self, o: Features) -> Features {
        Features(self.0 & !o.0)
    }
    pub fn is_empty(self) -> bool {
        self.0 == 0
    }
    pub fn iter(self) -> impl Iterator<Item = Feature> {
        Feature::ALL.iter().copied().filter(move |f| self.has(*f))
    }
    pub fn parse(text: &str) -> Option<Features> {
        text.split_whitespace().try_fold(Features::NONE, |all, word| {
            Some(all.union(match word {
                "none" => Features::NONE,
                "v2" => Features::V2,
                "v3" => Features::V3,
                "v4" => Features::V4,
                _ => Features::of(&[*Feature::ALL.iter().find(|f| f.key() == word)?]),
            }))
        })
    }

    pub const TOLD_AT_THE_START: Features = Features::of(&[Feature::Pclmul, Feature::Sse42, Feature::Aes, Feature::Sha, Feature::Vaes, Feature::Vpclmul, Feature::Gfni, Feature::Vbmi, Feature::Vbmi2, Feature::Vnni, Feature::Bitalg, Feature::Vpopcntdq]);
    pub fn start_word(self) -> u64 {
        self.iter().fold(0, |word, f| {
            let (leaf, bit) = f.place();
            if leaf == Leaf::Riscv {
                return word | 1 << bit;
            }
            let told = Features::TOLD_AT_THE_START.has(f);
            word | (told as u64) << (bit as u32 + 32 * (leaf != Leaf::Basic) as u32)
        })
    }

    pub fn of_this_machine() -> Features {
        crate::detect::features()
    }
    pub fn from_probe(word: u64) -> Features {
        let present = Feature::ALL.iter().copied().filter(|f| f.place().0 == Leaf::Riscv && word >> f.place().1 & 1 != 0);
        present.fold(Features::NONE, |all, f| all.union(Features::of(&[f])))
    }
    pub fn from_words(words: [u32; LEAVES], saved: u32) -> Features {
        let (ymm, zmm) = (saved & YMM_STATE == YMM_STATE, saved & ZMM_STATE == ZMM_STATE);
        let usable = |f: Feature| {
            if matches!(f.place().0, Leaf::Arm | Leaf::Wasm) || matches!(f, Feature::Cmpxchg16b | Feature::Lahf) {
                return true;
            }
            if f as u8 >= Feature::Avx512f as u8 {
                return zmm;
            }
            ymm || !matches!(f, Feature::Avx | Feature::Avx2 | Feature::Fma | Feature::F16c | Feature::Vaes | Feature::Vpclmul | Feature::AvxVnni)
        };
        let present = Feature::ALL.iter().copied().filter(|f| {
            let (leaf, bit) = f.place();
            leaf != Leaf::Riscv && words[leaf as usize] >> bit & 1 != 0 && usable(*f)
        });
        present.fold(Features::NONE, |all, f| all.union(Features::of(&[f])))
    }
}
impl std::fmt::Debug for Features {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.iter().map(Feature::name).collect::<Vec<_>>().join(", "))
    }
}
