pub struct Form {
    pub name: &'static str,
    pub args: &'static str,
    pub mask: u32,
    pub bits: u32,
}

macro_rules! kinds {
    ($($name:ident)*) => { $(
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct $name(pub u32);
    )* };
}
kinds! { Rrr Rrrr Rr Rri Shift Load Store Branch Amo Fence }

macro_rules! ops {
    ($($kind:ident $args:literal $mask:literal { $($name:ident $text:literal $bits:literal;)* })*) => {
        $($(pub const $name: $kind = $kind($bits);)*)*
        pub static FORMS: &[Form] = &[$($(Form { name: $text, args: $args, mask: $mask, bits: $bits },)*)*];
    };
}

ops! {
    Rri "d,s,i" 0x0000_707f {
        ADDI "addi" 0x0000_0013;
        SLTI "slti" 0x0000_2013;
        SLTIU "sltiu" 0x0000_3013;
        XORI "xori" 0x0000_4013;
        ORI "ori" 0x0000_6013;
        ANDI "andi" 0x0000_7013;
        ADDIW "addiw" 0x0000_001b;
    }
    Shift "d,s,6" 0xfc00_707f {
        SLLI "slli" 0x0000_1013;
        SRLI "srli" 0x0000_5013;
        SRAI "srai" 0x4000_5013;
        RORI "rori" 0x6000_5013;
        SLLI_UW "slli.uw" 0x0800_101b;
        BCLRI "bclri" 0x4800_1013;
        BEXTI "bexti" 0x4800_5013;
        BINVI "binvi" 0x6800_1013;
        BSETI "bseti" 0x2800_1013;
    }
    Shift "d,s,5" 0xfe00_707f {
        SLLIW "slliw" 0x0000_101b;
        SRLIW "srliw" 0x0000_501b;
        SRAIW "sraiw" 0x4000_501b;
        RORIW "roriw" 0x6000_501b;
    }
    Rrr "d,s,t" 0xfe00_707f {
        ADD "add" 0x0000_0033;
        SUB "sub" 0x4000_0033;
        SLL "sll" 0x0000_1033;
        SLT "slt" 0x0000_2033;
        SLTU "sltu" 0x0000_3033;
        XOR "xor" 0x0000_4033;
        SRL "srl" 0x0000_5033;
        SRA "sra" 0x4000_5033;
        OR "or" 0x0000_6033;
        AND "and" 0x0000_7033;
        ADDW "addw" 0x0000_003b;
        SUBW "subw" 0x4000_003b;
        SLLW "sllw" 0x0000_103b;
        SRLW "srlw" 0x0000_503b;
        SRAW "sraw" 0x4000_503b;
        MUL "mul" 0x0200_0033;
        MULH "mulh" 0x0200_1033;
        MULHSU "mulhsu" 0x0200_2033;
        MULHU "mulhu" 0x0200_3033;
        DIV "div" 0x0200_4033;
        DIVU "divu" 0x0200_5033;
        REM "rem" 0x0200_6033;
        REMU "remu" 0x0200_7033;
        MULW "mulw" 0x0200_003b;
        DIVW "divw" 0x0200_403b;
        DIVUW "divuw" 0x0200_503b;
        REMW "remw" 0x0200_603b;
        REMUW "remuw" 0x0200_703b;
        ADD_UW "add.uw" 0x0800_003b;
        SH1ADD "sh1add" 0x2000_2033;
        SH2ADD "sh2add" 0x2000_4033;
        SH3ADD "sh3add" 0x2000_6033;
        SH1ADD_UW "sh1add.uw" 0x2000_203b;
        SH2ADD_UW "sh2add.uw" 0x2000_403b;
        SH3ADD_UW "sh3add.uw" 0x2000_603b;
        ANDN "andn" 0x4000_7033;
        ORN "orn" 0x4000_6033;
        XNOR "xnor" 0x4000_4033;
        MIN "min" 0x0a00_4033;
        MINU "minu" 0x0a00_5033;
        MAX "max" 0x0a00_6033;
        MAXU "maxu" 0x0a00_7033;
        ROL "rol" 0x6000_1033;
        ROR "ror" 0x6000_5033;
        ROLW "rolw" 0x6000_103b;
        RORW "rorw" 0x6000_503b;
        BCLR "bclr" 0x4800_1033;
        BEXT "bext" 0x4800_5033;
        BINV "binv" 0x6800_1033;
        BSET "bset" 0x2800_1033;
        CZERO_EQZ "czero.eqz" 0x0e00_5033;
        CZERO_NEZ "czero.nez" 0x0e00_7033;
    }
    Rr "d,s" 0xfff0_707f {
        CLZ "clz" 0x6000_1013;
        CTZ "ctz" 0x6010_1013;
        CPOP "cpop" 0x6020_1013;
        SEXT_B "sext.b" 0x6040_1013;
        SEXT_H "sext.h" 0x6050_1013;
        CLZW "clzw" 0x6000_101b;
        CTZW "ctzw" 0x6010_101b;
        CPOPW "cpopw" 0x6020_101b;
        ZEXT_H "zext.h" 0x0800_403b;
        ORC_B "orc.b" 0x2870_5013;
        REV8 "rev8" 0x6b80_5013;
    }
    Load "d,o" 0x0000_707f {
        LB "lb" 0x0000_0003;
        LH "lh" 0x0000_1003;
        LW "lw" 0x0000_2003;
        LD "ld" 0x0000_3003;
        LBU "lbu" 0x0000_4003;
        LHU "lhu" 0x0000_5003;
        LWU "lwu" 0x0000_6003;
    }
    Load "D,o" 0x0000_707f {
        FLH "flh" 0x0000_1007;
        FLW "flw" 0x0000_2007;
        FLD "fld" 0x0000_3007;
    }
    Store "t,q" 0x0000_707f {
        SB "sb" 0x0000_0023;
        SH "sh" 0x0000_1023;
        SW "sw" 0x0000_2023;
        SD "sd" 0x0000_3023;
    }
    Store "T,q" 0x0000_707f {
        FSH "fsh" 0x0000_1027;
        FSW "fsw" 0x0000_2027;
        FSD "fsd" 0x0000_3027;
    }
    Branch "s,t,p" 0x0000_707f {
        BEQ "beq" 0x0000_0063;
        BNE "bne" 0x0000_1063;
        BLT "blt" 0x0000_4063;
        BGE "bge" 0x0000_5063;
        BLTU "bltu" 0x0000_6063;
        BGEU "bgeu" 0x0000_7063;
    }
    Rri "d,a" 0x0000_007f {
        JAL "jal" 0x0000_006f;
    }
    Rri "d,u" 0x0000_007f {
        LUI "lui" 0x0000_0037;
        AUIPC "auipc" 0x0000_0017;
    }
    Rri "d,o" 0x0000_707f {
        JALR "jalr" 0x0000_0067;
    }
    Fence "" 0xffff_ffff {
        ECALL "ecall" 0x0000_0073;
        EBREAK "ebreak" 0x0010_0073;
        UNIMP "unimp" 0xc000_1073;
        FENCE_TSO "fence.tso" 0x8330_000f;
        PAUSE "pause" 0x0100_000f;
        FENCE_I "fence.i" 0x0000_100f;
    }
    Fence "f" 0xf00f_ffff {
        FENCE "fence" 0x0000_000f;
    }
    Rri "d,c,s" 0x0000_707f {
        CSRRW "csrrw" 0x0000_1073;
        CSRRS "csrrs" 0x0000_2073;
    }
    Amo "d,b" 0xf9f0_707f {
        LR_W "lr.w" 0x1000_202f;
        LR_D "lr.d" 0x1000_302f;
    }
    Amo "d,t,b" 0xf800_707f {
        SC_W "sc.w" 0x1800_202f;
        SC_D "sc.d" 0x1800_302f;
        AMOSWAP_W "amoswap.w" 0x0800_202f;
        AMOSWAP_D "amoswap.d" 0x0800_302f;
        AMOADD_W "amoadd.w" 0x0000_202f;
        AMOADD_D "amoadd.d" 0x0000_302f;
        AMOXOR_W "amoxor.w" 0x2000_202f;
        AMOXOR_D "amoxor.d" 0x2000_302f;
        AMOAND_W "amoand.w" 0x6000_202f;
        AMOAND_D "amoand.d" 0x6000_302f;
        AMOOR_W "amoor.w" 0x4000_202f;
        AMOOR_D "amoor.d" 0x4000_302f;
        AMOMIN_W "amomin.w" 0x8000_202f;
        AMOMIN_D "amomin.d" 0x8000_302f;
        AMOMAX_W "amomax.w" 0xa000_202f;
        AMOMAX_D "amomax.d" 0xa000_302f;
        AMOMINU_W "amominu.w" 0xc000_202f;
        AMOMINU_D "amominu.d" 0xc000_302f;
        AMOMAXU_W "amomaxu.w" 0xe000_202f;
        AMOMAXU_D "amomaxu.d" 0xe000_302f;
    }
    Rrr "D,S,T,m" 0xfe00_007f {
        FADD_S "fadd.s" 0x0000_7053;
        FADD_D "fadd.d" 0x0200_7053;
        FSUB_S "fsub.s" 0x0800_7053;
        FSUB_D "fsub.d" 0x0a00_7053;
        FMUL_S "fmul.s" 0x1000_7053;
        FMUL_D "fmul.d" 0x1200_7053;
        FDIV_S "fdiv.s" 0x1800_7053;
        FDIV_D "fdiv.d" 0x1a00_7053;
    }
    Rrr "D,S,T" 0xfe00_707f {
        FSGNJ_S "fsgnj.s" 0x2000_0053;
        FSGNJ_D "fsgnj.d" 0x2200_0053;
        FSGNJN_S "fsgnjn.s" 0x2000_1053;
        FSGNJN_D "fsgnjn.d" 0x2200_1053;
        FSGNJX_S "fsgnjx.s" 0x2000_2053;
        FSGNJX_D "fsgnjx.d" 0x2200_2053;
        FMIN_S "fmin.s" 0x2800_0053;
        FMIN_D "fmin.d" 0x2a00_0053;
        FMAX_S "fmax.s" 0x2800_1053;
        FMAX_D "fmax.d" 0x2a00_1053;
    }
    Rrr "d,S,T" 0xfe00_707f {
        FLE_S "fle.s" 0xa000_0053;
        FLE_D "fle.d" 0xa200_0053;
        FLT_S "flt.s" 0xa000_1053;
        FLT_D "flt.d" 0xa200_1053;
        FEQ_S "feq.s" 0xa000_2053;
        FEQ_D "feq.d" 0xa200_2053;
    }
    Rr "D,S,m" 0xfff0_007f {
        FSQRT_S "fsqrt.s" 0x5800_7053;
        FSQRT_D "fsqrt.d" 0x5a00_7053;
        FCVT_S_D "fcvt.s.d" 0x4010_7053;
        FCVT_H_S "fcvt.h.s" 0x4400_7053;
        FCVT_H_D "fcvt.h.d" 0x4410_7053;
        FROUND_S "fround.s" 0x4040_7053;
        FROUND_D "fround.d" 0x4240_7053;
    }
    Rr "D,S" 0xfff0_707f {
        FCVT_D_S "fcvt.d.s" 0x4200_0053;
        FCVT_S_H "fcvt.s.h" 0x4020_0053;
        FCVT_D_H "fcvt.d.h" 0x4220_0053;
    }
    Rr "d,S,m" 0xfff0_007f {
        FCVT_W_S "fcvt.w.s" 0xc000_1053;
        FCVT_WU_S "fcvt.wu.s" 0xc010_1053;
        FCVT_L_S "fcvt.l.s" 0xc020_1053;
        FCVT_LU_S "fcvt.lu.s" 0xc030_1053;
        FCVT_W_D "fcvt.w.d" 0xc200_1053;
        FCVT_WU_D "fcvt.wu.d" 0xc210_1053;
        FCVT_L_D "fcvt.l.d" 0xc220_1053;
        FCVT_LU_D "fcvt.lu.d" 0xc230_1053;
    }
    Rr "d,S" 0xfff0_707f {
        FCLASS_S "fclass.s" 0xe000_1053;
        FCLASS_D "fclass.d" 0xe200_1053;
        FMV_X_W "fmv.x.w" 0xe000_0053;
        FMV_X_D "fmv.x.d" 0xe200_0053;
    }
    Rr "D,s,m" 0xfff0_007f {
        FCVT_S_W "fcvt.s.w" 0xd000_7053;
        FCVT_S_WU "fcvt.s.wu" 0xd010_7053;
        FCVT_S_L "fcvt.s.l" 0xd020_7053;
        FCVT_S_LU "fcvt.s.lu" 0xd030_7053;
        FCVT_D_L "fcvt.d.l" 0xd220_7053;
        FCVT_D_LU "fcvt.d.lu" 0xd230_7053;
    }
    Rr "D,s" 0xfff0_707f {
        FCVT_D_W "fcvt.d.w" 0xd200_0053;
        FCVT_D_WU "fcvt.d.wu" 0xd210_0053;
        FMV_W_X "fmv.w.x" 0xf000_0053;
        FMV_D_X "fmv.d.x" 0xf200_0053;
    }
    Rrrr "D,S,T,R,m" 0x0600_007f {
        FMADD_S "fmadd.s" 0x0000_7043;
        FMADD_D "fmadd.d" 0x0200_7043;
        FMSUB_S "fmsub.s" 0x0000_7047;
        FMSUB_D "fmsub.d" 0x0200_7047;
        FNMSUB_S "fnmsub.s" 0x0000_704b;
        FNMSUB_D "fnmsub.d" 0x0200_704b;
        FNMADD_S "fnmadd.s" 0x0000_704f;
        FNMADD_D "fnmadd.d" 0x0200_704f;
    }
}

pub const NEAREST: u32 = 0;
pub const TOWARD_ZERO: u32 = 1;
pub const DOWN: u32 = 2;
pub const UP: u32 = 3;

pub const TIME: u32 = 0xc01;
pub const FFLAGS: u32 = 0x001;

pub const ACQUIRE: u32 = 1 << 26;
pub const RELEASE: u32 = 1 << 25;

impl Rr {
    pub const fn rounding(self, mode: u32) -> Rr {
        Rr(self.0 & !0x7000 | mode << 12)
    }
}
impl Amo {
    pub const fn ordered(self, acquire: bool, release: bool) -> Amo {
        Amo(self.0 | if acquire { ACQUIRE } else { 0 } | if release { RELEASE } else { 0 })
    }
}
impl Branch {
    pub const fn negate(self) -> Branch {
        Branch(self.0 ^ 0x1000)
    }
}
pub const FENCE_RW_RW: Fence = Fence(0x0330_000f);
pub const FENCE_R_RW: Fence = Fence(0x0230_000f);
pub const FENCE_RW_W: Fence = Fence(0x0310_000f);
