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
kinds! { Rrr Rrrr Rr Rri Shift Load Store Branch Amo Fence V }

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
    V "v,w,x,M" 0xfc00_707f {
        VADD_VV "vadd.vv" 0x0200_0057;
        VANDN_VV "vandn.vv" 0x0600_0057;
        VSUB_VV "vsub.vv" 0x0a00_0057;
        VMINU_VV "vminu.vv" 0x1200_0057;
        VMIN_VV "vmin.vv" 0x1600_0057;
        VMAXU_VV "vmaxu.vv" 0x1a00_0057;
        VMAX_VV "vmax.vv" 0x1e00_0057;
        VAND_VV "vand.vv" 0x2600_0057;
        VOR_VV "vor.vv" 0x2a00_0057;
        VXOR_VV "vxor.vv" 0x2e00_0057;
        VRGATHER_VV "vrgather.vv" 0x3200_0057;
        VROR_VV "vror.vv" 0x5200_0057;
        VROL_VV "vrol.vv" 0x5600_0057;
        VSADDU_VV "vsaddu.vv" 0x8200_0057;
        VSADD_VV "vsadd.vv" 0x8600_0057;
        VSSUBU_VV "vssubu.vv" 0x8a00_0057;
        VSSUB_VV "vssub.vv" 0x8e00_0057;
        VSLL_VV "vsll.vv" 0x9600_0057;
        VSRL_VV "vsrl.vv" 0xa200_0057;
        VSRA_VV "vsra.vv" 0xa600_0057;
        VWSLL_VV "vwsll.vv" 0xd600_0057;
        VMSEQ_VV "vmseq.vv" 0x6200_0057;
        VMSNE_VV "vmsne.vv" 0x6600_0057;
        VMSLTU_VV "vmsltu.vv" 0x6a00_0057;
        VMSLT_VV "vmslt.vv" 0x6e00_0057;
        VMSLEU_VV "vmsleu.vv" 0x7200_0057;
        VMSLE_VV "vmsle.vv" 0x7600_0057;
    }
    V "v,w,s,M" 0xfc00_707f {
        VADD_VX "vadd.vx" 0x0200_4057;
        VANDN_VX "vandn.vx" 0x0600_4057;
        VSUB_VX "vsub.vx" 0x0a00_4057;
        VRSUB_VX "vrsub.vx" 0x0e00_4057;
        VMINU_VX "vminu.vx" 0x1200_4057;
        VMIN_VX "vmin.vx" 0x1600_4057;
        VMAXU_VX "vmaxu.vx" 0x1a00_4057;
        VMAX_VX "vmax.vx" 0x1e00_4057;
        VAND_VX "vand.vx" 0x2600_4057;
        VOR_VX "vor.vx" 0x2a00_4057;
        VXOR_VX "vxor.vx" 0x2e00_4057;
        VROR_VX "vror.vx" 0x5200_4057;
        VROL_VX "vrol.vx" 0x5600_4057;
        VSADDU_VX "vsaddu.vx" 0x8200_4057;
        VSADD_VX "vsadd.vx" 0x8600_4057;
        VSSUBU_VX "vssubu.vx" 0x8a00_4057;
        VSSUB_VX "vssub.vx" 0x8e00_4057;
        VSLL_VX "vsll.vx" 0x9600_4057;
        VWSLL_VX "vwsll.vx" 0xd600_4057;
        VNSRL_WX "vnsrl.wx" 0xb200_4057;
        VSRL_VX "vsrl.vx" 0xa200_4057;
        VSRA_VX "vsra.vx" 0xa600_4057;
        VMSEQ_VX "vmseq.vx" 0x6200_4057;
        VMSNE_VX "vmsne.vx" 0x6600_4057;
        VMSLTU_VX "vmsltu.vx" 0x6a00_4057;
        VMSLT_VX "vmslt.vx" 0x6e00_4057;
        VMSLEU_VX "vmsleu.vx" 0x7200_4057;
        VMSLE_VX "vmsle.vx" 0x7600_4057;
        VMSGTU_VX "vmsgtu.vx" 0x7a00_4057;
        VMSGT_VX "vmsgt.vx" 0x7e00_4057;
        VSLIDEUP_VX "vslideup.vx" 0x3a00_4057;
        VSLIDEDOWN_VX "vslidedown.vx" 0x3e00_4057;
    }
    V "v,w,y,M" 0xfc00_707f {
        VADD_VI "vadd.vi" 0x0200_3057;
        VRSUB_VI "vrsub.vi" 0x0e00_3057;
        VAND_VI "vand.vi" 0x2600_3057;
        VOR_VI "vor.vi" 0x2a00_3057;
        VXOR_VI "vxor.vi" 0x2e00_3057;
        VSADDU_VI "vsaddu.vi" 0x8200_3057;
        VSADD_VI "vsadd.vi" 0x8600_3057;
        VMSEQ_VI "vmseq.vi" 0x6200_3057;
        VMSNE_VI "vmsne.vi" 0x6600_3057;
        VMSLEU_VI "vmsleu.vi" 0x7200_3057;
        VMSLE_VI "vmsle.vi" 0x7600_3057;
        VMSGTU_VI "vmsgtu.vi" 0x7a00_3057;
        VMSGT_VI "vmsgt.vi" 0x7e00_3057;
    }
    V "v,w,z,M" 0xfc00_707f {
        VRGATHER_VI "vrgather.vi" 0x3200_3057;
        VSLIDEUP_VI "vslideup.vi" 0x3a00_3057;
        VSLIDEDOWN_VI "vslidedown.vi" 0x3e00_3057;
        VSLL_VI "vsll.vi" 0x9600_3057;
        VSRL_VI "vsrl.vi" 0xa200_3057;
        VSRA_VI "vsra.vi" 0xa600_3057;
        VWSLL_VI "vwsll.vi" 0xd600_3057;
        VNSRL_WI "vnsrl.wi" 0xb200_3057;
        VNSRA_WI "vnsra.wi" 0xb600_3057;
        VNCLIPU_WI "vnclipu.wi" 0xba00_3057;
        VNCLIP_WI "vnclip.wi" 0xbe00_3057;
    }
    V "v,w,r,M" 0xf800_707f {
        VROR_VI "vror.vi" 0x5200_3057;
    }
    V "v,w,x,N" 0xfe00_707f {
        VMERGE_VVM "vmerge.vvm" 0x5c00_0057;
    }
    V "v,w,s,N" 0xfe00_707f {
        VMERGE_VXM "vmerge.vxm" 0x5c00_4057;
    }
    V "v,w,y,N" 0xfe00_707f {
        VMERGE_VIM "vmerge.vim" 0x5c00_3057;
    }
    V "v,x" 0xfff0_707f {
        VMV_V_V "vmv.v.v" 0x5e00_0057;
    }
    V "v,s" 0xfff0_707f {
        VMV_V_X "vmv.v.x" 0x5e00_4057;
        VMV_S_X "vmv.s.x" 0x4200_6057;
    }
    V "v,y" 0xfff0_707f {
        VMV_V_I "vmv.v.i" 0x5e00_3057;
    }
    V "v,w" 0xfe0f_f07f {
        VMV1R_V "vmv1r.v" 0x9e00_3057;
    }
    V "v,w" 0xfe1f_f0ff {
        VMV2R_V "vmv2r.v" 0x9e00_b057;
    }
    V "v,w" 0xfe3f_f1ff {
        VMV4R_V "vmv4r.v" 0x9e01_b057;
    }
    V "v,w,x,M" 0xfc00_707f {
        VDIVU_VV "vdivu.vv" 0x8200_2057;
        VDIV_VV "vdiv.vv" 0x8600_2057;
        VREMU_VV "vremu.vv" 0x8a00_2057;
        VREM_VV "vrem.vv" 0x8e00_2057;
        VMULHU_VV "vmulhu.vv" 0x9200_2057;
        VMUL_VV "vmul.vv" 0x9600_2057;
        VMULHSU_VV "vmulhsu.vv" 0x9a00_2057;
        VMULH_VV "vmulh.vv" 0x9e00_2057;
        VWADDU_VV "vwaddu.vv" 0xc200_2057;
        VWADD_VV "vwadd.vv" 0xc600_2057;
        VWSUBU_VV "vwsubu.vv" 0xca00_2057;
        VWSUB_VV "vwsub.vv" 0xce00_2057;
        VWMULU_VV "vwmulu.vv" 0xe200_2057;
        VWMUL_VV "vwmul.vv" 0xee00_2057;
        VWADDU_WV "vwaddu.wv" 0xd200_2057;
        VWADD_WV "vwadd.wv" 0xd600_2057;
        VREDSUM_VS "vredsum.vs" 0x0200_2057;
        VREDAND_VS "vredand.vs" 0x0600_2057;
        VREDOR_VS "vredor.vs" 0x0a00_2057;
        VREDXOR_VS "vredxor.vs" 0x0e00_2057;
        VREDMINU_VS "vredminu.vs" 0x1200_2057;
        VREDMIN_VS "vredmin.vs" 0x1600_2057;
        VREDMAXU_VS "vredmaxu.vs" 0x1a00_2057;
        VREDMAX_VS "vredmax.vs" 0x1e00_2057;
    }
    V "v,w,s,M" 0xfc00_707f {
        VMUL_VX "vmul.vx" 0x9600_6057;
        VSLIDE1DOWN_VX "vslide1down.vx" 0x3e00_6057;
        VSLIDE1UP_VX "vslide1up.vx" 0x3a00_6057;
    }
    V "v,x,w,M" 0xfc00_707f {
        VMACC_VV "vmacc.vv" 0xb600_2057;
        VNMSAC_VV "vnmsac.vv" 0xbe00_2057;
        VWMACCU_VV "vwmaccu.vv" 0xf200_2057;
        VWMACC_VV "vwmacc.vv" 0xf600_2057;
    }
    V "d,w" 0xfe0f_f07f {
        VMV_X_S "vmv.x.s" 0x4200_2057;
    }
    V "d,w,M" 0xfc0f_f07f {
        VCPOP_M "vcpop.m" 0x4208_2057;
        VFIRST_M "vfirst.m" 0x4208_a057;
    }
    V "v,w,M" 0xfc0f_f07f {
        VZEXT_VF8 "vzext.vf8" 0x4a01_2057;
        VSEXT_VF8 "vsext.vf8" 0x4a01_a057;
        VZEXT_VF4 "vzext.vf4" 0x4a02_2057;
        VSEXT_VF4 "vsext.vf4" 0x4a02_a057;
        VZEXT_VF2 "vzext.vf2" 0x4a03_2057;
        VSEXT_VF2 "vsext.vf2" 0x4a03_a057;
        VBREV8_V "vbrev8.v" 0x4a04_2057;
        VREV8_V "vrev8.v" 0x4a04_a057;
        VBREV_V "vbrev.v" 0x4a05_2057;
        VCLZ_V "vclz.v" 0x4a06_2057;
        VCTZ_V "vctz.v" 0x4a06_a057;
        VCPOP_V "vcpop.v" 0x4a07_2057;
    }
    V "v,M" 0xfdff_f07f {
        VID_V "vid.v" 0x5208_a057;
    }
    V "v,w,x" 0xfe00_707f {
        VMANDN_MM "vmandn.mm" 0x6200_2057;
        VMAND_MM "vmand.mm" 0x6600_2057;
        VMOR_MM "vmor.mm" 0x6a00_2057;
        VMXOR_MM "vmxor.mm" 0x6e00_2057;
        VMNAND_MM "vmnand.mm" 0x7600_2057;
    }
    V "v,w,x,M" 0xfc00_707f {
        VFADD_VV "vfadd.vv" 0x0200_1057;
        VFSUB_VV "vfsub.vv" 0x0a00_1057;
        VFSGNJ_VV "vfsgnj.vv" 0x2200_1057;
        VFSGNJN_VV "vfsgnjn.vv" 0x2600_1057;
        VFSGNJX_VV "vfsgnjx.vv" 0x2a00_1057;
        VFDIV_VV "vfdiv.vv" 0x8200_1057;
        VFMUL_VV "vfmul.vv" 0x9200_1057;
        VMFEQ_VV "vmfeq.vv" 0x6200_1057;
        VMFLE_VV "vmfle.vv" 0x6600_1057;
        VMFLT_VV "vmflt.vv" 0x6e00_1057;
        VMFNE_VV "vmfne.vv" 0x7200_1057;
        VFREDUSUM_VS "vfredusum.vs" 0x0600_1057;
        VFREDOSUM_VS "vfredosum.vs" 0x0e00_1057;
    }
    V "v,w,S,M" 0xfc00_707f {
        VFADD_VF "vfadd.vf" 0x0200_5057;
        VFSUB_VF "vfsub.vf" 0x0a00_5057;
        VFSGNJ_VF "vfsgnj.vf" 0x2200_5057;
        VFDIV_VF "vfdiv.vf" 0x8200_5057;
        VFRDIV_VF "vfrdiv.vf" 0x8600_5057;
        VFMUL_VF "vfmul.vf" 0x9200_5057;
        VFRSUB_VF "vfrsub.vf" 0x9e00_5057;
        VFSLIDE1DOWN_VF "vfslide1down.vf" 0x3e00_5057;
        VMFEQ_VF "vmfeq.vf" 0x6200_5057;
        VMFLE_VF "vmfle.vf" 0x6600_5057;
        VMFLT_VF "vmflt.vf" 0x6e00_5057;
        VMFNE_VF "vmfne.vf" 0x7200_5057;
        VMFGT_VF "vmfgt.vf" 0x7600_5057;
        VMFGE_VF "vmfge.vf" 0x7e00_5057;
    }
    V "v,x,w,M" 0xfc00_707f {
        VFMACC_VV "vfmacc.vv" 0xb200_1057;
        VFNMACC_VV "vfnmacc.vv" 0xb600_1057;
        VFMSAC_VV "vfmsac.vv" 0xba00_1057;
        VFNMSAC_VV "vfnmsac.vv" 0xbe00_1057;
    }
    V "v,S,w,M" 0xfc00_707f {
        VFMACC_VF "vfmacc.vf" 0xb200_5057;
        VFNMACC_VF "vfnmacc.vf" 0xb600_5057;
        VFMSAC_VF "vfmsac.vf" 0xba00_5057;
        VFNMSAC_VF "vfnmsac.vf" 0xbe00_5057;
    }
    V "v,S" 0xfff0_707f {
        VFMV_V_F "vfmv.v.f" 0x5e00_5057;
        VFMV_S_F "vfmv.s.f" 0x4200_5057;
    }
    V "v,w,S,N" 0xfe00_707f {
        VFMERGE_VFM "vfmerge.vfm" 0x5c00_5057;
    }
    V "D,w" 0xfe0f_f07f {
        VFMV_F_S "vfmv.f.s" 0x4200_1057;
    }
    V "v,w,M" 0xfc0f_f07f {
        VFCVT_X_F_V "vfcvt.x.f.v" 0x4a00_9057;
        VFCVT_F_XU_V "vfcvt.f.xu.v" 0x4a01_1057;
        VFCVT_F_X_V "vfcvt.f.x.v" 0x4a01_9057;
        VFCVT_RTZ_XU_F_V "vfcvt.rtz.xu.f.v" 0x4a03_1057;
        VFCVT_RTZ_X_F_V "vfcvt.rtz.x.f.v" 0x4a03_9057;
        VFWCVT_F_XU_V "vfwcvt.f.xu.v" 0x4a05_1057;
        VFWCVT_F_X_V "vfwcvt.f.x.v" 0x4a05_9057;
        VFWCVT_F_F_V "vfwcvt.f.f.v" 0x4a06_1057;
        VFWCVT_RTZ_XU_F_V "vfwcvt.rtz.xu.f.v" 0x4a07_1057;
        VFWCVT_RTZ_X_F_V "vfwcvt.rtz.x.f.v" 0x4a07_9057;
        VFNCVT_F_XU_W "vfncvt.f.xu.w" 0x4a09_1057;
        VFNCVT_F_X_W "vfncvt.f.x.w" 0x4a09_9057;
        VFNCVT_F_F_W "vfncvt.f.f.w" 0x4a0a_1057;
        VFNCVT_RTZ_XU_F_W "vfncvt.rtz.xu.f.w" 0x4a0b_1057;
        VFNCVT_RTZ_X_F_W "vfncvt.rtz.x.f.w" 0x4a0b_9057;
        VFSQRT_V "vfsqrt.v" 0x4e00_1057;
    }
    V "v,b,M" 0xfdf0_707f {
        VLE8_V "vle8.v" 0x0200_0007;
        VLE16_V "vle16.v" 0x0200_5007;
        VLE32_V "vle32.v" 0x0200_6007;
        VLE64_V "vle64.v" 0x0200_7007;
        VSE8_V "vse8.v" 0x0200_0027;
        VSE16_V "vse16.v" 0x0200_5027;
        VSE32_V "vse32.v" 0x0200_6027;
        VSE64_V "vse64.v" 0x0200_7027;
    }
    V "v,b,t,M" 0xfc00_707f {
        VLSE8_V "vlse8.v" 0x0a00_0007;
        VLSE16_V "vlse16.v" 0x0a00_5007;
        VLSE32_V "vlse32.v" 0x0a00_6007;
        VLSE64_V "vlse64.v" 0x0a00_7007;
    }
    V "d,z,k" 0xc000_707f {
        VSETIVLI "vsetivli" 0xc000_7057;
    }
    V "d,s,k" 0xc000_707f {
        VSETVLI "vsetvli" 0x0000_7057;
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

pub const VARIES: u32 = 1 << 25;
impl V {
    pub const fn masked(self) -> V {
        V(self.0 & !VARIES)
    }
}

pub const TAIL_KEPT: u8 = 0;
pub const TAIL_FREE: u8 = 0xc0;
pub const REGISTERS: u8 = 7;
pub const TWO: u8 = 1;
pub const FOUR: u8 = 2;
pub const HALF: u8 = 7;
pub const QUARTER: u8 = 6;
pub const EIGHTH: u8 = 5;
pub const fn lanes_of(size_log2: u32) -> u8 {
    (size_log2 << 3) as u8 | TAIL_FREE
}
