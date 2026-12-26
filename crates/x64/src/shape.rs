use crate::asm::{L, Vop, vop};
use std::sync::OnceLock;

#[derive(Clone, Copy)]
pub enum Order {
    RegRm,
    RmReg,
    RegVRm,
    RmVReg,
    RegRmV,
}

pub const G: i8 = i8::MIN;
pub const K: i8 = i8::MIN + 1;

fn only_128(o: Vop) -> bool {
    use vop::*;
    matches!(
        o,
        VMOVD | VMOVD_ST | VMOVQ_GPR | VMOVQ_GPR_ST | VMOVQ | VMOVQ_ST | VMOVHLPS | VMOVLHPS | VMOVLPD | VMOVHPD | VMOVLPD_ST | VMOVHPD_ST | VINSERTPS | VEXTRACTPS_ST | VPINSRB | VPINSRW | VPINSRD | VPINSRQ
            | VPEXTRB_ST | VPEXTRW_ST | VPEXTRD_ST | VPEXTRQ_ST | VPHMINPOSUW | ANDN | PDEP | PEXT | MULX | BZHI | BEXTR | SHLX | SARX | SHRX | RORX
    )
}

pub fn shape(o: Vop, l: L, mem: bool) -> Option<(Order, [i8; 3])> {
    use Order::*;
    use vop::*;
    let f = 16i8 << l as i8;
    let x = l == L::X;
    o.name()?;
    if !x && only_128(o) {
        return None;
    }
    Some(match o {
        VMOVUPS | VMOVUPD | VMOVAPS | VMOVAPD | VMOVDQU | VMOVDQA | VSQRTPS | VSQRTPD | VRSQRTPS | VRCPPS | VPABSB | VPABSW | VPABSD | VPTEST | VTESTPS | VTESTPD
        | VCVTDQ2PS | VCVTTPS2DQ | VCVTPS2DQ | VMOVSHDUP | VMOVSLDUP | VPSHUFD | VPSHUFHW | VPSHUFLW | VPERMILPS | VPERMILPD | VROUNDPS | VROUNDPD | VPABSQ | VPOPCNTB | VPOPCNTW | VPOPCNTD
        | VPOPCNTQ | VPLZCNTD | VPLZCNTQ | VCVTUDQ2PS | VCVTQQ2PD | VCVTUQQ2PD | VMOVDQU8 | VMOVDQU16 | VMOVDQU32 | VMOVDQU64 => {
            (RegRm, [f, 0, f])
        }
        VPERMQ | VPERMPD if !x => (RegRm, [f, 0, f]),
        VPHMINPOSUW => (RegRm, [f, 0, f]),
        VMOVUPS_ST | VMOVUPD_ST | VMOVAPS_ST | VMOVAPD_ST | VMOVDQU_ST | VMOVDQA_ST | VMOVDQU8_ST | VMOVDQU16_ST | VMOVDQU32_ST
        | VMOVDQU64_ST => (RmReg, [f, 0, f]),
        VMOVNTPS_ST | VMOVNTDQ_ST if mem => (RmReg, [f, 0, f]),
        VMOVDDUP => (RegRm, [f, 0, if x && mem { 8 } else { f }]),
        VMOVSS if mem => (RegRm, [16, 0, 4]),
        VMOVSD if mem => (RegRm, [16, 0, 8]),
        VMOVSS => (RegVRm, [16, 16, 16]),
        VMOVSD => (RegVRm, [16, 16, 16]),
        VMOVSS_ST if mem => (RmReg, [16, 0, 4]),
        VMOVSD_ST if mem => (RmReg, [16, 0, 8]),
        VMOVD => (RegRm, [16, 0, -4]),
        VMOVD_ST => (RmReg, [16, 0, -4]),
        VMOVQ_GPR => (RegRm, [16, 0, -8]),
        VMOVQ_GPR_ST => (RmReg, [16, 0, -8]),
        VMOVQ => (RegRm, [16, 0, 8]),
        VMOVQ_ST => (RmReg, [16, 0, 8]),
        VMOVHLPS | VMOVLHPS if !mem => (RegVRm, [16, 16, 16]),
        VMOVLPD | VMOVHPD if mem => (RegVRm, [16, 16, 8]),
        VMOVLPD_ST | VMOVHPD_ST if mem => (RmReg, [16, 0, 8]),
        VUCOMISS | VCOMISS => (RegRm, [16, 0, 4]),
        VUCOMISD | VCOMISD => (RegRm, [16, 0, 8]),
        VCVTSI2SS | VCVTSI2SD => (RegVRm, [16, 16, G]),
        VCVTTSS2SI | VCVTSS2SI => (RegRm, [G, 0, 4]),
        VCVTTSD2SI | VCVTSD2SI => (RegRm, [G, 0, 8]),
        VCVTUDQ2PD | VCVTPS2PD | VCVTDQ2PD | VCVTPH2PS | VPMOVSXBW | VPMOVSXWD | VPMOVSXDQ | VPMOVZXBW | VPMOVZXWD | VPMOVZXDQ => (RegRm, [f, 0, f / 2]),
        VPMOVSXBD | VPMOVSXWQ | VPMOVZXBD | VPMOVZXWQ => (RegRm, [f, 0, f / 4]),
        VPMOVSXBQ | VPMOVZXBQ => (RegRm, [f, 0, f / 8]),
        VCVTPD2PS | VCVTTPD2DQ | VCVTPD2DQ => (RegRm, [(f / 2).max(16), 0, f]),
        VCVTPS2PH_ST => (RmReg, [f, 0, f / 2]),
        VPBROADCASTB => (RegRm, [f, 0, 1]),
        VPBROADCASTW => (RegRm, [f, 0, 2]),
        VPBROADCASTD | VBROADCASTSS => (RegRm, [f, 0, 4]),
        VPBROADCASTQ => (RegRm, [f, 0, 8]),
        VBROADCASTSD if !x => (RegRm, [f, 0, 8]),
        VBROADCASTF128 | VBROADCASTI128 if !x && mem => (RegRm, [f, 0, 16]),
        VINSERTF128 | VINSERTI128 if !x => (RegVRm, [f, f, 16]),
        VEXTRACTF128_ST | VEXTRACTI128_ST if !x => (RmReg, [f, 0, 16]),
        VPINSRB => (RegVRm, [16, 16, if mem { -1 } else { -4 }]),
        VPINSRW => (RegVRm, [16, 16, if mem { -2 } else { -4 }]),
        VPINSRD => (RegVRm, [16, 16, -4]),
        VPINSRQ => (RegVRm, [16, 16, -8]),
        VPEXTRB_ST => (RmReg, [16, 0, if mem { -1 } else { -4 }]),
        VPEXTRW_ST => (RmReg, [16, 0, if mem { -2 } else { -4 }]),
        VPEXTRD_ST | VEXTRACTPS_ST => (RmReg, [16, 0, -4]),
        VPEXTRQ_ST => (RmReg, [16, 0, -8]),
        VINSERTPS => (RegVRm, [16, 16, 4]),
        VPMOVMSKB | VMOVMSKPS | VMOVMSKPD if !mem => (RegRm, [-4, 0, f]),
        VPMASKMOVD | VPMASKMOVQ | VMASKMOVPS | VMASKMOVPD if mem => (RegVRm, [f, f, f]),
        VPMASKMOVD_ST | VPMASKMOVQ_ST | VMASKMOVPS_ST | VMASKMOVPD_ST if mem => (RmVReg, [f, f, f]),
        VPSLLW | VPSLLD | VPSLLQ | VPSRLW | VPSRLD | VPSRLQ | VPSRAW | VPSRAD => (RegVRm, [f, f, 16]),
        VPERMD | VPERMPS | VPERM2F128 | VPERM2I128 if !x => (RegVRm, [f, f, f]),
        VADDSS | VMULSS | VSUBSS | VMINSS | VDIVSS | VMAXSS | VSQRTSS | VCVTSS2SD | VCMPSS | VROUNDSS => (RegVRm, [16, 16, 4]),
        VADDSD | VMULSD | VSUBSD | VMINSD | VDIVSD | VMAXSD | VSQRTSD | VCVTSD2SS | VCMPSD | VROUNDSD => (RegVRm, [16, 16, 8]),
        VINSERTI64X4 if l == L::Z => (RegVRm, [f, f, 32]),
        VEXTRACTI64X4_ST if l == L::Z => (RmReg, [f, 0, 32]),
        VSHUFI32X4 | VSHUFI64X2 | VPERMQV if !x => (RegVRm, [f, f, f]),
        VPBROADCASTB_GPR | VPBROADCASTW_GPR | VPBROADCASTD_GPR if !mem => (RegRm, [f, 0, -4]),
        VPBROADCASTQ_GPR if !mem => (RegRm, [f, 0, -8]),
        VPMOVWB_ST | VPMOVDW_ST | VPMOVQD_ST | VPMOVUSWB_ST | VPMOVUSDW_ST | VPMOVUSQD_ST | VPMOVSWB_ST | VPMOVSDW_ST | VPMOVSQD_ST => (RmReg, [f, 0, f / 2]),
        VPMOVDB_ST | VPMOVQW_ST | VPMOVUSDB_ST | VPMOVSDB_ST => (RmReg, [f, 0, f / 4]),
        VPMOVQB_ST => (RmReg, [f, 0, f / 8]),
        VPCOMPRESSD_ST | VPCOMPRESSQ_ST if !mem => (RmReg, [f, 0, f]),
        VPCMPB_K | VPCMPW_K | VPCMPD_K | VPCMPQ_K | VPCMPUB_K | VPCMPUW_K | VPCMPUD_K | VPCMPUQ_K | VCMPPS_K | VCMPPD_K | VPTESTMB | VPTESTMW | VPTESTMD | VPTESTMQ | VPTESTNMB | VPTESTNMW
        | VPTESTNMD | VPTESTNMQ => (RegVRm, [K, f, f]),
        VPMOVM2B | VPMOVM2W | VPMOVM2D | VPMOVM2Q if !mem => (RegRm, [f, 0, K]),
        VPMOVB2M | VPMOVW2M | VPMOVD2M | VPMOVQ2M if !mem => (RegRm, [K, 0, f]),
        KANDB | KANDW | KANDD | KANDQ | KANDNB | KANDNW | KANDND | KANDNQ | KORB | KORW | KORD | KORQ | KXNORB | KXNORW | KXNORD | KXNORQ | KXORB | KXORW | KXORD | KXORQ | KUNPCKBW | KUNPCKWD
        | KUNPCKDQ
            if l == L::Y && !mem =>
        {
            (RegVRm, [K, K, K])
        }
        KNOTB | KNOTW | KNOTD | KNOTQ | KORTESTB | KORTESTW | KORTESTD | KORTESTQ | KSHIFTRB | KSHIFTRW | KSHIFTRD | KSHIFTRQ | KSHIFTLB | KSHIFTLW | KSHIFTLD | KSHIFTLQ if x && !mem => (RegRm, [K, 0, K]),
        KMOVB | KMOVW | KMOVD | KMOVQ if x && !mem => (RegRm, [K, 0, K]),
        KMOVB if x => (RegRm, [K, 0, 1]),
        KMOVW if x => (RegRm, [K, 0, 2]),
        KMOVD if x => (RegRm, [K, 0, 4]),
        KMOVQ if x => (RegRm, [K, 0, 8]),
        KMOVB_ST if x && mem => (RmReg, [K, 0, 1]),
        KMOVW_ST if x && mem => (RmReg, [K, 0, 2]),
        KMOVD_ST if x && mem => (RmReg, [K, 0, 4]),
        KMOVQ_ST if x && mem => (RmReg, [K, 0, 8]),
        KMOVB_GPR | KMOVW_GPR | KMOVD_GPR if x && !mem => (RegRm, [K, 0, -4]),
        KMOVQ_GPR if x && !mem => (RegRm, [K, 0, -8]),
        KMOVB_TO_GPR | KMOVW_TO_GPR | KMOVD_TO_GPR if x && !mem => (RegRm, [-4, 0, K]),
        KMOVQ_TO_GPR if x && !mem => (RegRm, [-8, 0, K]),
        VPGATHERDD | VPGATHERDQ | VPGATHERQD | VPGATHERQQ | VGATHERDPS | VGATHERDPD | VGATHERQPS | VGATHERQPD => return None,
        ANDN | PDEP | PEXT | MULX => (RegVRm, [G, G, G]),
        BZHI | BEXTR | SHLX | SARX | SHRX => (RegRmV, [G, G, G]),
        RORX => (RegRm, [G, 0, G]),
        VMOVSS_ST | VMOVSD_ST | VMOVHLPS | VMOVLHPS | VMOVLPD | VMOVHPD | VMOVLPD_ST | VMOVHPD_ST | VBROADCASTSD | VBROADCASTF128 | VBROADCASTI128 | VINSERTF128
        | VINSERTI128 | VEXTRACTF128_ST | VEXTRACTI128_ST | VPMASKMOVD | VPMASKMOVQ | VMASKMOVPS | VMASKMOVPD | VPMASKMOVD_ST | VPMASKMOVQ_ST | VMASKMOVPS_ST | VMASKMOVPD_ST
        | VPERMD | VPERMPS | VPERM2F128 | VPERM2I128 | BLS | VINSERTI64X4 | VEXTRACTI64X4_ST | VSHUFI32X4 | VSHUFI64X2 | VPERMQV | VPBROADCASTB_GPR | VPBROADCASTW_GPR | VPBROADCASTD_GPR
        | VPBROADCASTQ_GPR | VPMOVM2B | VPMOVM2W | VPMOVM2D | VPMOVM2Q | VPMOVB2M | VPMOVW2M | VPMOVD2M | VPMOVQ2M | VMOVNTPS_ST | VMOVNTDQ_ST | VPCOMPRESSD_ST | VPCOMPRESSQ_ST
        | VPERMQ | VPERMPD | VPMOVMSKB | VMOVMSKPS | VMOVMSKPD => return None,
        _ if !o.needs_evex() && o.is_mask_op() => return None,
        _ if !o.needs_evex() && o.0 & 0x309 == 0x209 && matches!(o.0 & 0xff, 0x99..=0xbf) => (RegVRm, [16, 16, if o.0 >> 12 & 1 != 0 { 8 } else { 4 }]),
        _ => (RegVRm, [f, f, f]),
    })
}


impl Vop {
    pub const fn evex_form(self) -> Option<Vop> {
        use vop::*;
        if self.needs_evex() {
            return Some(self);
        }
        let none = matches!(
            self,
            VRSQRTPS | VRCPPS | VHADDPS | VHADDPD | VADDSUBPS | VADDSUBPD | VCMPPS | VCMPPD | VCMPSS | VCMPSD | VPTEST | VTESTPS | VTESTPD | VPHADDW | VPHADDD | VPHMINPOSUW | VPSIGNB | VPSIGNW | VPSIGND
                | VPCMPEQB | VPCMPEQW | VPCMPEQD | VPCMPEQQ | VPCMPGTB | VPCMPGTW | VPCMPGTD | VPCMPGTQ | VPERM2F128 | VPERM2I128 | VBLENDPS | VBLENDPD | VPBLENDW | VPBLENDD | VBLENDVPS | VBLENDVPD
                | VPBLENDVB | VPMOVMSKB | VMOVMSKPS | VMOVMSKPD | VPMASKMOVD | VPMASKMOVD_ST | VPMASKMOVQ | VPMASKMOVQ_ST | VMASKMOVPS | VMASKMOVPS_ST | VMASKMOVPD | VMASKMOVPD_ST | VPGATHERDD
                | VPGATHERDQ | VPGATHERQD | VPGATHERQQ | VGATHERDPS | VGATHERDPD | VGATHERQPS | VGATHERQPD | ANDN | PDEP | PEXT | MULX | BZHI | BEXTR | SHLX | SARX | SHRX | RORX | BLS
        );
        if none || self.is_mask_op() {
            return None;
        }
        let quad = matches!(
            self,
            VMOVUPD | VMOVUPD_ST | VMOVAPD | VMOVAPD_ST | VMOVSD | VMOVSD_ST | VMOVQ | VMOVQ_ST | VMOVLPD | VMOVHPD | VMOVLPD_ST | VMOVHPD_ST | VMOVDDUP | VADDPD | VADDSD | VMULPD | VMULSD | VSUBPD
                | VSUBSD | VMINPD | VMINSD | VDIVPD | VDIVSD | VMAXPD | VMAXSD | VSQRTPD | VSQRTSD | VANDPD | VANDNPD | VORPD | VXORPD | VROUNDPD | VROUNDSD | VUCOMISD | VCOMISD | VCVTSD2SS | VCVTPD2PS
                | VCVTTPD2DQ | VCVTPD2DQ | VPADDQ | VPSUBQ | VPMULUDQ | VPMULDQ | VPSLLQ | VPSRLQ | VSHUFPD | VUNPCKLPD | VUNPCKHPD | VPUNPCKLQDQ | VPUNPCKHQDQ | VPERMILPDV | VPERMILPD | VBROADCASTSD
                | VPBROADCASTQ | VGF2P8AFFINEQB
        );
        Some(self.wide_if(quad).evex())
    }
    pub const fn is_mask_op(self) -> bool {
        !self.needs_evex() && matches!(self.0 & 0x3ff, 0x141..=0x147 | 0x14a | 0x14b | 0x190..=0x193 | 0x198 | 0x199 | 0x330..=0x333)
    }
    pub fn is_before_avx(self) -> bool {
        use vop::*;
        let since_avx = matches!(
            self,
            VTESTPS | VTESTPD | VPSLLVD | VPSLLVQ | VPSRLVD | VPSRLVQ | VPSRAVD | VPERMD | VPERMPS | VPERMQ | VPERMPD | VPERM2F128 | VPERM2I128 | VPERMILPSV | VPERMILPDV | VPERMILPS | VPERMILPD
                | VPBLENDD | VBLENDVPS | VBLENDVPD | VPBLENDVB | VBROADCASTSS | VBROADCASTSD | VBROADCASTF128 | VBROADCASTI128 | VPBROADCASTB | VPBROADCASTW | VPBROADCASTD | VPBROADCASTQ | VINSERTF128
                | VEXTRACTF128_ST | VINSERTI128 | VEXTRACTI128_ST | VPMASKMOVD | VPMASKMOVD_ST | VPMASKMOVQ | VPMASKMOVQ_ST | VMASKMOVPS | VMASKMOVPS_ST | VMASKMOVPD | VMASKMOVPD_ST | VPGATHERDD
                | VPGATHERDQ | VPGATHERQD | VPGATHERQQ | VGATHERDPS | VGATHERDPD | VGATHERQPS | VGATHERQPD | VCVTPH2PS | VCVTPS2PH_ST | ANDN | PDEP | PEXT | MULX | BZHI | BEXTR | SHLX | SARX | SHRX | RORX
                | BLS
        );
        let fused = self.0 & 0xf00 == 0x600 && matches!(self.0 & 0xff, 0x96..=0xbf);
        !(since_avx || fused || self.needs_evex() || self.is_mask_op())
    }
    pub fn wants_alignment(self) -> bool {
        use vop::*;
        !matches!(self, VMOVUPS | VMOVUPD | VMOVDQU | VMOVAPS | VMOVAPD | VMOVDQA | VMOVUPS_ST | VMOVUPD_ST | VMOVDQU_ST) && !self.stores() && self.folds(L::X) == 16
    }
    pub fn commutes(self) -> bool {
        use vop::*;
        matches!(
            self,
            VANDPS | VANDPD | VORPS | VORPD | VXORPS | VXORPD | VPADDB | VPADDW | VPADDD | VPADDQ | VPADDSB | VPADDSW | VPADDUSB | VPADDUSW | VPMULLW | VPMULLD | VPMULHW
                | VPMULHUW | VPMULUDQ | VPMULDQ | VPMADDWD | VPMULHRSW | VPAVGB | VPAVGW | VPSADBW | VPMINUB | VPMINSW | VPMAXUB | VPMAXSW | VPMINSB | VPMINSD | VPMINUW | VPMINUD | VPMAXSB | VPMAXSD | VPMAXUW
                | VPMAXUD | VPAND | VPOR | VPXOR | VPCMPEQB | VPCMPEQW | VPCMPEQD | VPCMPEQQ
        )
    }
    pub fn commutes_for_numbers(self) -> bool {
        use vop::*;
        self.commutes() || matches!(self, VADDPS | VADDPD | VMULPS | VMULPD | VADDSS | VADDSD | VMULSS | VMULSD)
    }
    pub const fn before_avx(self) -> Vop {
        match self {
            vop::VPBLENDVB => Vop(0x610),
            vop::VBLENDVPS => Vop(0x614),
            vop::VBLENDVPD => Vop(0x615),
            o => o,
        }
    }
    pub const fn takes_mask(self) -> bool {
        use vop::*;
        !matches!(
            self,
            VUCOMISS | VUCOMISD | VCOMISS | VCOMISD | VCVTSI2SS | VCVTSI2SD | VCVTTSS2SI | VCVTTSD2SI | VCVTSS2SI | VCVTSD2SI | VMOVD | VMOVD_ST | VMOVQ | VMOVQ_ST | VMOVQ_GPR | VMOVQ_GPR_ST | VMOVHLPS
                | VMOVLHPS | VMOVLPD | VMOVHPD | VMOVLPD_ST | VMOVHPD_ST | VMOVNTPS_ST | VMOVNTDQ_ST | VINSERTPS | VEXTRACTPS_ST | VPINSRB | VPINSRW | VPINSRD | VPINSRQ | VPEXTRB_ST | VPEXTRW_ST
                | VPEXTRD_ST | VPEXTRQ_ST | VPSADBW | VPMOVM2B | VPMOVM2W | VPMOVM2D | VPMOVM2Q | VPMOVB2M | VPMOVW2M | VPMOVD2M | VPMOVQ2M
                | VAESENC | VAESENCLAST | VAESDEC | VAESDECLAST | VPCLMULQDQ
        )
    }
    pub fn lane_for_each(self) -> Option<u8> {
        use vop::*;
        let whole = matches!(
            self,
            VADDPS | VADDPD | VSUBPS | VSUBPD | VMULPS | VMULPD | VDIVPS | VDIVPD | VMINPS | VMINPD | VMAXPS | VMAXPD | VSQRTPS | VSQRTPD | VROUNDPS | VROUNDPD | VANDPS | VANDPD | VANDNPS | VANDNPD | VORPS
                | VORPD | VXORPS | VXORPD | VPADDD | VPADDQ | VPSUBD | VPSUBQ | VPMULLD | VPMULLQ | VPMULDQ | VPMULUDQ | VPMINSD | VPMINSQ | VPMINUD | VPMINUQ | VPMAXSD | VPMAXSQ | VPMAXUD | VPMAXUQ | VPABSD
                | VPABSQ | VPAND | VPANDQ | VPANDN | VPANDNQ | VPOR | VPORQ | VPXOR | VPXORQ | VPTERNLOGD | VPTERNLOGQ | VPSLLVD | VPSLLVQ | VPSRLVD | VPSRLVQ | VPSRAVD | VPSRAVQ | VPROLVD | VPROLVQ | VPRORVD
                | VPRORVQ | VPBLENDMD | VPBLENDMQ | VPCMPD_K | VPCMPQ_K | VPCMPUD_K | VPCMPUQ_K | VCMPPS_K | VCMPPD_K | VPTESTMD | VPTESTMQ | VPTESTNMD | VPTESTNMQ | VCVTDQ2PS | VCVTUDQ2PS | VCVTTPS2DQ
                | VCVTQQ2PD | VCVTUQQ2PD
        );
        let fused = self.0 & 0xf00 == 0x600 && matches!(self.0 & 0xf, 6 | 7 | 8 | 10 | 12 | 14) && matches!(self.0 & 0xf0, 0x90 | 0xa0 | 0xb0);
        let o = if self.needs_evex() && !whole { return Vop::from_evex(self.0).filter(|o| !o.needs_evex()).and_then(Vop::lane_for_each) } else { self };
        (whole || fused).then(|| o.evex_form()).flatten().map(|o| 4 << (o.0 >> 12 & 1))
    }
    pub fn stores(self) -> bool {
        matches!(shape(self, L::X, false).or_else(|| shape(self, L::Z, false)).or_else(|| shape(self, L::X, true)), Some((Order::RmReg | Order::RmVReg, _)))
    }
    pub fn from_evex(bits: u32) -> Option<Vop> {
        static NAMED: OnceLock<Vec<Vop>> = OnceLock::new();
        let named = NAMED.get_or_init(|| {
            let mut all = vec![Vop(0); 1 << 13];
            for o in Vop::ALL.iter().rev() {
                if let Some(e) = o.evex_form() {
                    all[e.0 as usize & 0x1fff] = *o;
                }
            }
            all
        });
        Some(named[bits as usize & 0x1fff]).filter(|o| o.0 != 0)
    }
    pub fn memory_bytes(self, l: L) -> u32 {
        if [vop::VCVTSI2SS, vop::VCVTSI2SD].iter().any(|o| (o.0 ^ self.0) & 0xfff == 0) {
            return if self.0 >> 12 & 1 != 0 { 8 } else { 4 };
        }
        let o = if self.needs_evex() { Vop::from_evex(self.0) } else { Some(self) };
        let bytes = o.and_then(|o| shape(o, l, true)).map(|s| s.1[2].unsigned_abs() as u32);
        bytes.filter(|n| *n <= 64).unwrap_or_else(|| panic!("{self:?} has no memory operand with {l:?}"))
    }
    pub fn folds(self, l: L) -> u8 {
        let o = if self.needs_evex() { Vop::from_evex(self.0) } else { Some(self) };
        o.and_then(|o| shape(o, l, true)).map(|s| s.1[2].unsigned_abs()).filter(|n| *n <= 64).unwrap_or(0)
    }
}
