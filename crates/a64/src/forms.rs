use crate::decode::{Arg, Offset};
use crate::imm;
use crate::op::*;
use std::sync::LazyLock;

type Read = fn(u32) -> Option<Arg>;

pub struct Form {
    pub name: &'static str,
    mask: u32,
    value: u32,
    pub args: Vec<Read>,
}

const fn field(w: u32, at: u32, len: u32) -> u32 {
    w >> at & ((1 << len) - 1)
}
fn signed(w: u32, at: u32, len: u32) -> i64 {
    ((field(w, at, len) << (32 - len)) as i32 >> (32 - len)) as i64
}
fn width(w: u32) -> Width {
    if w >> 31 != 0 { Width::X } else { Width::W }
}
fn all_lanes(w: u32) -> Option<Arr> {
    let (size, q) = (field(w, 22, 2), w >> 30 & 1 != 0);
    if size == 3 && !q { None } else { Some(Arr::new(size, q)) }
}

macro_rules! regs {
    ($($x:ident $wide:ident $own:ident $s:ident $d:ident $h:ident $b:ident $q:ident $f:ident = $at:expr;)*) => { $(
        pub fn $x(w: u32) -> Option<Arg> { Some(Arg::Gp(Width::X, field(w, $at, 5))) }
        pub fn $wide(w: u32) -> Option<Arg> { Some(Arg::Gp(Width::W, field(w, $at, 5))) }
        pub fn $own(w: u32) -> Option<Arg> { Some(Arg::Gp(width(w), field(w, $at, 5))) }
        pub fn $b(w: u32) -> Option<Arg> { Some(Arg::Fp(0, field(w, $at, 5))) }
        pub fn $h(w: u32) -> Option<Arg> { Some(Arg::Fp(1, field(w, $at, 5))) }
        pub fn $s(w: u32) -> Option<Arg> { Some(Arg::Fp(2, field(w, $at, 5))) }
        pub fn $d(w: u32) -> Option<Arg> { Some(Arg::Fp(3, field(w, $at, 5))) }
        pub fn $q(w: u32) -> Option<Arg> { Some(Arg::Fp(4, field(w, $at, 5))) }
        pub fn $f(w: u32) -> Option<Arg> { Some(Arg::Fp(match field(w, 22, 2) { 0 => 2, 1 => 3, 3 => 1, _ => return None }, field(w, $at, 5))) }
    )* };
}
#[allow(dead_code)]
mod reg {
    use super::*;
    regs! {
        xd wd rd sd dd hd bd qd fd = 0;
        xn wn rn sn dn hn bn qn f_n = 5;
        xm wm rm sm dm hm bm qm fm = 16;
        xa wa ra sa da ha ba qa fa = 10;
    }
}
use reg::*;

fn sp_d(w: u32) -> Option<Arg> {
    Some(Arg::GpOrSp(width(w), field(w, 0, 5)))
}
fn sp_n(w: u32) -> Option<Arg> {
    Some(Arg::GpOrSp(width(w), field(w, 5, 5)))
}
fn imm12_shift(w: u32) -> Option<Arg> {
    Some(Arg::Shift(Shift::Lsl, field(w, 22, 1) * 12))
}
fn by_register(w: u32) -> Option<Arg> {
    let amount = field(w, 10, 6);
    let kind = [Shift::Lsl, Shift::Lsr, Shift::Asr, Shift::Ror][field(w, 22, 2) as usize];
    (width(w) == Width::X || amount < 32).then_some(Arg::Shift(kind, amount))
}
fn by_register_no_ror(w: u32) -> Option<Arg> {
    by_register(w).filter(|_| field(w, 22, 2) != 3)
}
const EXTENDS: [Extend; 8] = [Extend::Uxtb, Extend::Uxth, Extend::Uxtw, Extend::Uxtx, Extend::Sxtb, Extend::Sxth, Extend::Sxtw, Extend::Sxtx];
fn extended_m(w: u32) -> Option<Arg> {
    let wide = width(w) == Width::X && field(w, 13, 2) == 3;
    Some(Arg::Gp(if wide { Width::X } else { Width::W }, field(w, 16, 5)))
}
fn by_extend(w: u32) -> Option<Arg> {
    let by = field(w, 10, 3);
    let kind = EXTENDS[field(w, 13, 3) as usize];
    let natural = if width(w) == Width::X { Extend::Uxtx } else { Extend::Uxtw };
    let flags = field(w, 29, 1) != 0;
    let sp = field(w, 5, 5) == 31 || !flags && field(w, 0, 5) == 31;
    match by {
        5.. => None,
        _ if kind == natural && sp => Some(Arg::Shift(Shift::Lsl, by)),
        _ => Some(Arg::Extend(kind, by)),
    }
}
fn imm12(w: u32) -> Option<Arg> {
    Some(Arg::Hex(field(w, 10, 12) as i64))
}
fn logical(w: u32) -> Option<Arg> {
    imm::logical_value(field(w, 10, 13), width(w).bits()).map(Arg::Bits)
}
fn code(w: u32) -> Option<Arg> {
    Some(Arg::Code(field(w, 5, 16)))
}
fn imm16(w: u32) -> Option<Arg> {
    Some(Arg::Hex(field(w, 5, 16) as i64))
}
fn move_shift(w: u32) -> Option<Arg> {
    let by = field(w, 21, 2) * 16;
    (by < width(w).bits()).then_some(Arg::Shift(Shift::Lsl, by))
}
fn small(w: u32, at: u32) -> Option<Arg> {
    let same = width(w) == Width::X && field(w, 22, 1) == 1 || width(w) == Width::W && field(w, 22, 1) == 0 && field(w, 15, 1) == 0 && field(w, 21, 1) == 0;
    same.then_some(Arg::Hex(field(w, at, 6) as i64))
}
fn rotate(w: u32) -> Option<Arg> {
    small(w, 16)
}
fn last(w: u32) -> Option<Arg> {
    small(w, 10)
}
fn cond(w: u32) -> Option<Arg> {
    condition(field(w, 12, 4))
}
fn condition(c: u32) -> Option<Arg> {
    const ALL: [Cond; 16] = [Cond::Eq, Cond::Ne, Cond::Hs, Cond::Lo, Cond::Mi, Cond::Pl, Cond::Vs, Cond::Vc, Cond::Hi, Cond::Ls, Cond::Ge, Cond::Lt, Cond::Gt, Cond::Le, Cond::Al, Cond::Nv];
    Some(Arg::Cond(ALL[c as usize]))
}
fn branch_cond(w: u32) -> Option<Arg> {
    condition(field(w, 0, 4))
}
fn flags(w: u32) -> Option<Arg> {
    Some(Arg::Hex(field(w, 0, 4) as i64))
}
fn imm5(w: u32) -> Option<Arg> {
    Some(Arg::Hex(field(w, 16, 5) as i64))
}
fn target26(w: u32) -> Option<Arg> {
    Some(Arg::Target(signed(w, 0, 26) * 4))
}
fn target19(w: u32) -> Option<Arg> {
    Some(Arg::Target(signed(w, 5, 19) * 4))
}
fn target14(w: u32) -> Option<Arg> {
    Some(Arg::Target(signed(w, 5, 14) * 4))
}
fn tested(w: u32) -> Option<Arg> {
    Some(Arg::Hex((field(w, 31, 1) << 5 | field(w, 19, 5)) as i64))
}
fn pc21(w: u32) -> Option<Arg> {
    Some(Arg::Target(signed(w, 5, 19) << 2 | field(w, 29, 2) as i64))
}
fn page21(w: u32) -> Option<Arg> {
    Some(Arg::Page((signed(w, 5, 19) << 2 | field(w, 29, 2) as i64) << 12))
}
fn access_log2(w: u32) -> u32 {
    Access(w & 0xc4c0_0000).log2()
}
fn at(w: u32, offset: Offset) -> Option<Arg> {
    Some(Arg::Mem { base: field(w, 5, 5), offset })
}
fn base(w: u32) -> Option<Arg> {
    at(w, Offset::Imm(0))
}
fn scaled(w: u32) -> Option<Arg> {
    at(w, Offset::Imm((field(w, 10, 12) << access_log2(w)) as i64))
}
fn unscaled(w: u32) -> Option<Arg> {
    at(w, Offset::Imm(signed(w, 12, 9)))
}
fn before(w: u32) -> Option<Arg> {
    at(w, Offset::PreImm(signed(w, 12, 9)))
}
fn after(w: u32) -> Option<Arg> {
    at(w, Offset::PostImm(signed(w, 12, 9)))
}
fn indexed(w: u32) -> Option<Arg> {
    let extend = EXTENDS[field(w, 13, 3) as usize];
    let by = (field(w, 12, 1) != 0).then(|| access_log2(w));
    if field(w, 14, 1) == 0 { None } else { at(w, Offset::Reg { index: field(w, 16, 5), extend, by }) }
}
fn pair_offset(w: u32) -> i64 {
    signed(w, 15, 7) << Pair(w).log2()
}
fn pair_at(w: u32) -> Option<Arg> {
    at(w, Offset::Imm(pair_offset(w)))
}
fn pair_before(w: u32) -> Option<Arg> {
    at(w, Offset::PreImm(pair_offset(w)))
}
fn pair_after(w: u32) -> Option<Arg> {
    at(w, Offset::PostImm(pair_offset(w)))
}
fn prefetched_at(w: u32) -> Option<Arg> {
    if field(w, 3, 2) == 3 { None } else { prefetched(w) }
}
fn prefetched(w: u32) -> Option<Arg> {
    Some(Arg::Prefetch(field(w, 0, 5)))
}
fn system(w: u32) -> Option<Arg> {
    Some(Arg::System(field(w, 5, 15)))
}
fn even(w: u32, at: u32, wide: bool, add: u32) -> Option<Arg> {
    let n = field(w, at, 5);
    (n & 1 == 0).then_some(Arg::Gp(if wide { Width::X } else { Width::W }, n + add))
}
fn zero_float(_: u32) -> Option<Arg> {
    Some(Arg::Name("#0.0"))
}
fn zero(_: u32) -> Option<Arg> {
    Some(Arg::Code(0))
}
fn float_imm(w: u32) -> Option<Arg> {
    Some(Arg::Float(imm::float_value(field(w, 13, 8))))
}

macro_rules! vectors {
    ($($name:ident $lanes:ident $at:expr;)*) => { $(fn $name(w: u32) -> Option<Arg> { Some(Arg::Vec(field(w, $at, 5), $lanes(w)?)) })* };
}
fn int_lanes(w: u32) -> Option<Arr> {
    all_lanes(w)
}
fn byte_lanes(w: u32) -> Option<Arr> {
    Some(Arr::new(0, field(w, 30, 1) != 0))
}
fn single_lanes(w: u32) -> Option<Arr> {
    Some(Arr::new(2, field(w, 30, 1) != 0))
}
fn double_lanes(_: u32) -> Option<Arr> {
    Some(Arr::D2)
}
fn float_lanes(w: u32) -> Option<Arr> {
    let double = field(w, 22, 1) != 0;
    if double && field(w, 30, 1) == 0 { None } else { Some(Arr::new(2 + double as u32, field(w, 30, 1) != 0)) }
}
fn half_lanes(w: u32) -> Option<Arr> {
    Some(Arr::new(1, field(w, 30, 1) != 0))
}
fn wide_lanes(w: u32) -> Option<Arr> {
    if field(w, 22, 2) == 3 { None } else { Some(Arr::new(field(w, 22, 2) + 1, true)) }
}
fn paired_lanes(w: u32) -> Option<Arr> {
    if field(w, 22, 2) == 3 { None } else { Some(Arr::new(field(w, 22, 2) + 1, field(w, 30, 1) != 0)) }
}
fn narrow_float(w: u32) -> Option<Arr> {
    Some(Arr::new(1 + field(w, 22, 1), field(w, 30, 1) != 0))
}
fn wide_float(w: u32) -> Option<Arr> {
    Some(Arr::new(2 + field(w, 22, 1), true))
}
fn shift_lanes(w: u32) -> Option<Arr> {
    let size = 31u32.checked_sub(field(w, 19, 4).leading_zeros())?;
    if size == 3 && field(w, 30, 1) == 0 { None } else { Some(Arr::new(size, field(w, 30, 1) != 0)) }
}
fn shift_narrow(w: u32) -> Option<Arr> {
    shift_size(w).filter(|s| *s < 3).map(|s| Arr::new(s, field(w, 30, 1) != 0))
}
fn shift_wide(w: u32) -> Option<Arr> {
    shift_size(w).filter(|s| *s < 3).map(|s| Arr::new(s + 1, true))
}
fn shift_size(w: u32) -> Option<u32> {
    31u32.checked_sub(field(w, 19, 4).leading_zeros())
}
fn copy_size(w: u32) -> Option<u32> {
    Some(field(w, 16, 5).trailing_zeros()).filter(|s| *s < 4)
}
fn copy_lanes(w: u32) -> Option<Arr> {
    copy_size(w).filter(|s| *s < 3 || field(w, 30, 1) != 0).map(|s| Arr::new(s, field(w, 30, 1) != 0))
}
vectors! {
    vd int_lanes 0; vn int_lanes 5; vm int_lanes 16;
    bvd byte_lanes 0; bvn byte_lanes 5; bvm byte_lanes 16;
    svd single_lanes 0;
    dvd double_lanes 0;
    fvd float_lanes 0; fvn float_lanes 5; fvm float_lanes 16;
    hvd half_lanes 0; hvn half_lanes 5; hvm half_lanes 16;
    wvd wide_lanes 0; wvn wide_lanes 5;
    pvd paired_lanes 0;
    nfvd narrow_float 0; nfvn narrow_float 5; wfvd wide_float 0; wfvn wide_float 5;
    shvd shift_lanes 0; shvn shift_lanes 5; snvd shift_narrow 0; snvn shift_narrow 5; swvd shift_wide 0; swvn shift_wide 5;
    cvd copy_lanes 0;
}
fn ssvd(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 0, 5), Arr::S4))
}
fn ssvn(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 5, 5), Arr::S4))
}
fn ssvm(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 16, 5), Arr::S4))
}
fn ddvd(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 0, 5), Arr::D2))
}
fn ddvn(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 5, 5), Arr::D2))
}
fn ddvm(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 16, 5), Arr::D2))
}
fn bbvd(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 0, 5), Arr::B16))
}
fn bbvn(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 5, 5), Arr::B16))
}
fn bbvm(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 16, 5), Arr::B16))
}
fn bbva(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 10, 5), Arr::B16))
}
fn quad_d(w: u32) -> Option<Arg> {
    Some(Arg::Quad(field(w, 0, 5)))
}
fn d_lanes_n(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 5, 5), Arr::new(3, field(w, 30, 1) != 0)))
}
fn d_lanes_m(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 16, 5), Arr::new(3, field(w, 30, 1) != 0)))
}
fn shift_left(w: u32) -> Option<Arg> {
    Some(Arg::Hex((field(w, 16, 7) - (8 << shift_size(w)?)) as i64))
}
fn shift_right(w: u32) -> Option<Arg> {
    Some(Arg::Hex(((16 << shift_size(w)?) - field(w, 16, 7)) as i64))
}
fn whole_lane(w: u32) -> Option<Arg> {
    Some(Arg::Dec(8 << field(w, 22, 2)))
}
fn across_d(w: u32) -> Option<Arg> {
    Some(Arg::Fp(across_size(w)?, field(w, 0, 5)))
}
fn across_long_d(w: u32) -> Option<Arg> {
    Some(Arg::Fp(across_size(w)? + 1, field(w, 0, 5)))
}
fn across_size(w: u32) -> Option<u32> {
    let (size, full) = (field(w, 22, 2), field(w, 30, 1) != 0);
    (size < 2 || size == 2 && full).then_some(size)
}
fn scalar_d(w: u32) -> Option<Arg> {
    Some(Arg::Fp(field(w, 22, 2), field(w, 0, 5)))
}
fn scalar_n(w: u32) -> Option<Arg> {
    Some(Arg::Fp(field(w, 22, 2), field(w, 5, 5)))
}
fn scalar_m(w: u32) -> Option<Arg> {
    Some(Arg::Fp(field(w, 22, 2), field(w, 16, 5)))
}
fn fscalar_d(w: u32) -> Option<Arg> {
    Some(Arg::Fp(2 + field(w, 22, 1), field(w, 0, 5)))
}
fn fscalar_n(w: u32) -> Option<Arg> {
    Some(Arg::Fp(2 + field(w, 22, 1), field(w, 5, 5)))
}
fn fscalar_m(w: u32) -> Option<Arg> {
    Some(Arg::Fp(2 + field(w, 22, 1), field(w, 16, 5)))
}
fn pairwise_n(w: u32) -> Option<Arg> {
    Some(Arg::Vec(field(w, 5, 5), if field(w, 22, 1) != 0 { Arr::D2 } else { Arr::S2 }))
}
fn ext_first(w: u32) -> Option<Arg> {
    let v = field(w, 11, 4);
    (field(w, 30, 1) != 0 || v < 8).then_some(Arg::Hex(v as i64))
}
fn tables(w: u32) -> Option<Arg> {
    Some(Arg::Many { first: field(w, 5, 5), count: field(w, 13, 2) + 1, arr: Arr::B16 })
}
fn thirds(w: u32) -> Option<Arg> {
    let (size, full) = (field(w, 10, 2), field(w, 30, 1) != 0);
    (size < 3 || full).then(|| Arg::Many { first: field(w, 0, 5), count: 3, arr: Arr::new(size, full) })
}
fn copy_lane(w: u32, at: u32) -> Option<Arg> {
    let log2 = copy_size(w)?;
    Some(Arg::Lane { reg: field(w, at, 5), log2, lane: field(w, 16, 5) >> (log2 + 1) })
}
fn lane_n(w: u32) -> Option<Arg> {
    copy_lane(w, 5)
}
fn lane_d(w: u32) -> Option<Arg> {
    copy_lane(w, 0)
}
fn lane_from(w: u32) -> Option<Arg> {
    let log2 = copy_size(w)?;
    Some(Arg::Lane { reg: field(w, 5, 5), log2, lane: field(w, 11, 4) >> log2 })
}
fn copy_gp(w: u32) -> Option<Arg> {
    Some(Arg::Gp(if copy_size(w)? == 3 { Width::X } else { Width::W }, field(w, 5, 5)))
}
fn copy_gp_full(w: u32) -> Option<Arg> {
    copy_lanes(w).and_then(|_| copy_gp(w))
}
fn copy_scalar(w: u32) -> Option<Arg> {
    Some(Arg::Fp(copy_size(w)?, field(w, 0, 5)))
}
fn umov_d(w: u32) -> Option<Arg> {
    let wide = field(w, 30, 1) != 0;
    (wide == (copy_size(w)? == 3)).then_some(Arg::Gp(if wide { Width::X } else { Width::W }, field(w, 0, 5)))
}
fn smov_d(w: u32) -> Option<Arg> {
    let wide = field(w, 30, 1);
    (copy_size(w)? < 2 + wide).then_some(Arg::Gp(if wide != 0 { Width::X } else { Width::W }, field(w, 0, 5)))
}
fn indexed_lane(w: u32, float: bool) -> Option<Arg> {
    let (size, h, l, m) = (field(w, 22, 2), field(w, 11, 1), field(w, 21, 1), field(w, 20, 1));
    let (log2, reg, lane) = match (size, float) {
        (1, false) => (1, field(w, 16, 4), h << 2 | l << 1 | m),
        (2, _) => (2, field(w, 16, 5), h << 1 | l),
        (3, true) if l == 0 => (3, field(w, 16, 5), h),
        _ => return None,
    };
    Some(Arg::Lane { reg, log2, lane })
}
fn int_by_lane(w: u32) -> Option<Arg> {
    indexed_lane(w, false)
}
fn float_by_lane(w: u32) -> Option<Arg> {
    indexed_lane(w, true)
}
fn dot_by_lane(w: u32) -> Option<Arg> {
    Some(Arg::Lane { reg: field(w, 16, 5), log2: 4, lane: field(w, 11, 1) << 1 | field(w, 21, 1) })
}
fn structure_lanes(w: u32) -> Option<Arr> {
    Some(Arr::new(field(w, 10, 2), field(w, 30, 1) != 0))
}
fn structure(w: u32) -> Option<Arg> {
    let count = match (field(w, 24, 1), field(w, 12, 4), field(w, 21, 1)) {
        (0, 7, _) => 1,
        (0, 10 | 8, _) => 2,
        (0, 6 | 4, _) => 3,
        (0, 2 | 0, _) => 4,
        (_, o, r) => 1 + r + (o & 2),
    };
    let arr = structure_lanes(w)?;
    let interleaved = field(w, 24, 1) == 0 && matches!(field(w, 12, 4), 8 | 4 | 0);
    if interleaved && arr == Arr::D1 { None } else { Some(Arg::Many { first: field(w, 0, 5), count, arr }) }
}
fn structure_after(w: u32) -> Option<Arg> {
    let Arg::Many { count, arr, .. } = structure(w)? else { return None };
    let each = if field(w, 24, 1) == 0 { 8 << field(w, 30, 1) } else { 1 << arr.size() };
    stepped(w, count * each)
}
fn stepped(w: u32, bytes: u32) -> Option<Arg> {
    let m = field(w, 16, 5);
    at(w, if m == 31 { Offset::PostSize(bytes) } else { Offset::PostReg(m) })
}
fn single(w: u32) -> Option<(u32, u32)> {
    let index = field(w, 30, 1) << 3 | field(w, 10, 3);
    match field(w, 13, 3) {
        0 => Some((0, index)),
        2 if index & 1 == 0 => Some((1, index >> 1)),
        4 if index & 3 == 0 => Some((2, index >> 2)),
        4 if index & 7 == 1 => Some((3, index >> 3)),
        _ => None,
    }
}
fn one_lane(w: u32) -> Option<Arg> {
    single(w).map(|(log2, lane)| Arg::ManyLane { first: field(w, 0, 5), log2, lane })
}
fn one_lane_after(w: u32) -> Option<Arg> {
    stepped(w, 1 << single(w)?.0)
}
fn byte_of(w: u32) -> u32 {
    field(w, 16, 3) << 5 | field(w, 5, 5)
}
fn modified_byte(w: u32) -> Option<Arg> {
    Some(Arg::Hex(byte_of(w) as i64))
}
fn modified_shift(w: u32) -> Option<Arg> {
    Some(Arg::Shift(Shift::Lsl, field(w, 13, 2) * 8))
}
fn modified_ones(w: u32) -> Option<Arg> {
    Some(Arg::Name(if field(w, 12, 1) != 0 { "msl #16" } else { "msl #8" }))
}
fn modified_mask(w: u32) -> Option<Arg> {
    Some(Arg::Mask((0..8).fold(0, |v, k| v | if byte_of(w) >> k & 1 != 0 { 0xff << (8 * k) } else { 0 })))
}
fn modified_float(w: u32) -> Option<Arg> {
    Some(Arg::Float(imm::float_value(byte_of(w))))
}

fn stem(name: &str) -> &'static str {
    static NAMES: std::sync::Mutex<Vec<&'static str>> = std::sync::Mutex::new(vec![]);
    let name = name.split('_').next().unwrap().to_lowercase();
    let mut names = NAMES.lock().unwrap();
    if let Some(n) = names.iter().find(|n| **n == name) {
        return n;
    }
    names.push(name.leak());
    names[names.len() - 1]
}

#[derive(Default)]
struct Table(Vec<Form>);
impl Table {
    fn add(&mut self, name: &str, mask: u32, value: u32, args: &[Read]) {
        debug_assert_eq!(value & !mask, 0, "{name} {mask:#x} {value:#x}");
        self.0.push(Form { name: stem(name), mask, value, args: args.to_vec() });
    }
    fn both(&mut self, name: &str, mask: u32, value: u32, args: &[Read]) {
        self.add(name, mask | 1 << 30, value, args);
        let second = format!("{}2", stem(name));
        self.add(&second, mask | 1 << 30, value | 1 << 30, args);
    }

    fn integers(&mut self) {
        for &(name, v) in Alu::ALL {
            match v >> 24 & 0x1f {
                0x0b => {
                    let flags = v >> 29 & 1 != 0;
                    let d: Read = if flags { rd } else { sp_d };
                    self.add(name, 0x7f20_0000, v, &[rd, rn, rm, by_register_no_ror]);
                    self.add(name, 0x7fe0_0000, v | 1 << 21, &[d, sp_n, extended_m, by_extend]);
                    self.add(name, 0x7f80_0000, v & 0x6000_0000 | 0x1100_0000, &[d, sp_n, imm12, imm12_shift]);
                }
                0x0a => {
                    self.add(name, 0x7f20_0000, v, &[rd, rn, rm, by_register]);
                    if v >> 21 & 1 == 0 {
                        self.add(name, 0x7f80_0000, v & 0x6000_0000 | 0x1200_0000, &[if v == ANDS.0 { rd } else { sp_d }, rn, logical]);
                    }
                }
                0x1b => {}
                _ => self.add(name, 0x7fe0_fc00, v, &[rd, rn, rm]),
            }
        }
        for &(name, v) in Wide3::ALL {
            let args: [Read; 3] = match v {
                0x9b40_7c00 | 0x9bc0_7c00 => [xd, xn, xm],
                0x9b20_7c00 | 0x9ba0_7c00 => continue,
                _ if v >> 31 != 0 => [wd, wn, xm],
                _ => [wd, wn, wm],
            };
            self.add(name, 0xffe0_fc00, v, &args);
        }
        for &(name, v) in Mul4::ALL {
            if v >> 31 != 0 { self.add(name, 0xffe0_8000, v, &[xd, wn, wm, xa]) } else { self.add(name, 0x7fe0_8000, v, &[rd, rn, rm, ra]) }
        }
        for &(name, v) in Alu2::ALL {
            if v == REV32.0 { self.add(name, 0xffff_fc00, v, &[xd, xn]) } else { self.add(name, 0x7fff_fc00, v, &[rd, rn]) }
        }
        self.add("rev", 0xffff_fc00, 0x5ac0_0800, &[wd, wn]);
        self.add("rev", 0xffff_fc00, 0xdac0_0c00, &[xd, xn]);
        for &(name, v) in Bits::ALL {
            self.add(name, 0x7f80_0000, v, &[rd, rn, rotate, last]);
        }
        self.add("extr", 0x7fa0_0000, 0x1380_0000, &[rd, rn, rm, last]);
        for (name, v) in [("movn", 0x1280_0000), ("movz", 0x5280_0000), ("movk", 0x7280_0000)] {
            self.add(name, 0x7f80_0000, v, &[rd, imm16, move_shift]);
        }
        for &(name, v) in Sel::ALL {
            if v == FCSEL.0 { self.add(name, 0xff20_0c00, v, &[fd, f_n, fm, cond]) } else { self.add(name, 0x7fe0_0c00, v, &[rd, rn, rm, cond]) }
        }
        for &(name, v) in Ccmp::ALL {
            self.add(name, 0x7fe0_0c10, v, &[rn, rm, flags, cond]);
            self.add(name, 0x7fe0_0c10, v | 1 << 11, &[rn, imm5, flags, cond]);
        }
    }

    fn control(&mut self) {
        self.add("adr", 0x9f00_0000, 0x1000_0000, &[xd, pc21]);
        self.add("adrp", 0x9f00_0000, 0x9000_0000, &[xd, page21]);
        self.add("b", 0xfc00_0000, 0x1400_0000, &[target26]);
        self.add("bl", 0xfc00_0000, 0x9400_0000, &[target26]);
        self.add("b", 0xff00_0010, 0x5400_0000, &[branch_cond, target19]);
        self.add("cbz", 0x7f00_0000, 0x3400_0000, &[rd, target19]);
        self.add("cbnz", 0x7f00_0000, 0x3500_0000, &[rd, target19]);
        self.add("tbz", 0x7f00_0000, 0x3600_0000, &[rd, tested, target14]);
        self.add("tbnz", 0x7f00_0000, 0x3700_0000, &[rd, tested, target14]);
        self.add("br", 0xffff_fc1f, 0xd61f_0000, &[xn]);
        self.add("blr", 0xffff_fc1f, 0xd63f_0000, &[xn]);
        self.add("ret", 0xffff_fc1f, 0xd65f_0000, &[xn]);
        self.add("brk", 0xffe0_001f, 0xd420_0000, &[code]);
        self.add("svc", 0xffe0_001f, 0xd400_0001, &[code]);
        self.add("udf", 0xffff_0000, 0, &[|w| Some(Arg::Hex(field(w, 0, 16) as i64))]);
        self.add("nop", u32::MAX, 0xd503_201f, &[]);
        self.add("yield", u32::MAX, 0xd503_203f, &[]);
        for &(name, v) in Barrier::ALL {
            let args: &[Read] = match name {
                "DMB_ISHLD" => &[|_| Some(Arg::Name("ishld"))],
                "DMB_ISHST" => &[|_| Some(Arg::Name("ishst"))],
                "ISB" => &[],
                _ => &[|_| Some(Arg::Name("ish"))],
            };
            self.add(name, u32::MAX, v, args);
        }
        self.add("mrs", 0xfff0_0000, 0xd530_0000, &[xd, system]);
        self.add("msr", 0xfff0_0000, 0xd510_0000, &[system, xd]);
    }

    fn memory(&mut self) {
        for &(name, Access(v)) in ACCESSES {
            let t: Read = match name.rsplit('_').next().unwrap() {
                "PRFM" => prefetched,
                "X" | "LDRSW" => xd,
                "B" => bd,
                "H" => hd,
                "S" => sd,
                "D" => dd,
                "Q" => qd,
                _ => wd,
            };
            let near = stem(name).replacen("ldr", "ldur", 1).replacen("str", "stur", 1).replacen("prfm", "prfum", 1);
            self.add(name, 0xffc0_0000, v | 0x3900_0000, &[t, scaled]);
            self.add(&near, 0xffe0_0c00, v | 0x3800_0000, &[t, unscaled]);
            self.add(name, 0xffe0_0c00, v | 0x3820_0800, &[if v == PRFM.0 { prefetched_at } else { t }, indexed]);
            if v != PRFM.0 {
                self.add(name, 0xffe0_0c00, v | 0x3800_0400, &[t, after]);
                self.add(name, 0xffe0_0c00, v | 0x3800_0c00, &[t, before]);
            }
        }
        for (v, t) in [(0x1800_0000, wd as Read), (0x5800_0000, xd), (0x9800_0000, xd), (0xd800_0000, prefetched), (0x1c00_0000, sd), (0x5c00_0000, dd), (0x9c00_0000, qd)] {
            self.add(["ldr", "ldrsw", "prfm"][(v == 0x9800_0000u32) as usize + 2 * (v == 0xd800_0000) as usize], 0xff00_0000, v, &[t, target19]);
        }
        for &(name, v) in Pair::ALL {
            let (t, u): (Read, Read) = match name.rsplit('_').next().unwrap() {
                "W" => (wd, wa),
                "S" => (sd, sa),
                "D" => (dd, da),
                "Q" => (qd, qa),
                _ => (xd, xa),
            };
            self.add(name, 0xffc0_0000, v | 0x0100_0000, &[t, u, pair_at]);
            self.add(name, 0xffc0_0000, v | 0x0080_0000, &[t, u, pair_after]);
            self.add(name, 0xffc0_0000, v | 0x0180_0000, &[t, u, pair_before]);
            if v != LDPSW.0 {
                self.add(&stem(name).replace('p', "np"), 0xffc0_0000, v, &[t, u, pair_at]);
            }
        }
        for log2 in 0..4u32 {
            let t: Read = if log2 == 3 { xd } else { wd };
            let s: Read = if log2 == 3 { xm } else { wm };
            let end = ["b", "h", "", ""][log2 as usize];
            for order in 0..4u32 {
                let (a, l) = (order & 1, order >> 1);
                let suffix = format!("{}{}{end}", ["", "a"][a as usize], ["", "l"][l as usize]);
                for &(name, v) in Rmw::ALL {
                    self.add(&format!("{name}{suffix}"), 0xffe0_fc00, v | log2 << 30 | a << 23 | l << 22, &[s, t, base]);
                }
                self.add(&format!("cas{suffix}"), 0xffe0_fc00, 0x08a0_7c00 | log2 << 30 | a << 22 | l << 15, &[s, t, base]);
                if log2 >= 2 {
                    let pair: &[Read] = if log2 == 3 {
                        &[|w| even(w, 16, true, 0), |w| even(w, 16, true, 1), |w| even(w, 0, true, 0), |w| even(w, 0, true, 1), base]
                    } else {
                        &[|w| even(w, 16, false, 0), |w| even(w, 16, false, 1), |w| even(w, 0, false, 0), |w| even(w, 0, false, 1), base]
                    };
                    self.add(&format!("casp{suffix}"), 0xffe0_fc00, 0x0820_7c00 | (log2 - 2) << 30 | a << 22 | l << 15, pair);
                }
            }
            for &(name, v) in Sync::ALL {
                self.add(&format!("{name}{end}"), 0xffff_fc00, v | log2 << 30, &[t, base]);
            }
            for &(name, v) in StoreX::ALL {
                self.add(&format!("{name}{end}"), 0xffe0_fc00, v | log2 << 30, &[wm, t, base]);
            }
        }
        for &(name, v) in Multi::ALL {
            self.add(name, 0xbfff_f000, v, &[structure, base]);
            self.add(name, 0xbfe0_f000, v | 1 << 23, &[structure, structure_after]);
        }
        for &(name, v) in OneLane::ALL {
            self.add(name, 0xbfff_2000, v, &[one_lane, base]);
            self.add(name, 0xbfe0_2000, v | 1 << 23, &[one_lane, one_lane_after]);
        }
    }

    fn floats(&mut self) {
        for &(name, v) in Fp3::ALL {
            self.add(name, 0xff20_fc00, v, &[fd, f_n, fm]);
        }
        for &(name, v) in Fp2::ALL {
            let to: Option<Read> = match name {
                "FCVT_TO_S" => Some(sd),
                "FCVT_TO_D" => Some(dd),
                "FCVT_TO_H" => Some(hd),
                _ => None,
            };
            for kind in [0u32, 1, 3] {
                let same = matches!((name, kind), ("FCVT_TO_S", 0) | ("FCVT_TO_D", 1) | ("FCVT_TO_H", 3));
                if !same {
                    self.add(name, 0xffff_fc00, v | kind << 22, &[to.unwrap_or(fd), f_n]);
                }
            }
        }
        for &(name, v) in Fp4::ALL {
            self.add(name, 0xff20_8000, v, &[fd, f_n, fm, fa]);
        }
        for (name, v) in [("fcmp", 0x1e20_2000), ("fcmpe", 0x1e20_2010)] {
            self.add(name, 0xff20_fc1f, v, &[f_n, fm]);
            self.add(name, 0xff3f_fc1f, v | 8, &[f_n, zero_float]);
        }
        self.add("fccmp", 0xff20_0c10, 0x1e20_0400, &[f_n, fm, flags, cond]);
        self.add("fmov", 0xff20_1fe0, 0x1e20_1000, &[fd, float_imm]);
        for &(name, v) in ToInt::ALL {
            self.add(name, 0x7f3f_fc00, v, &[rd, f_n]);
        }
        for &(name, v) in FromInt::ALL {
            self.add(name, 0x7f3f_fc00, v, &[fd, rn]);
        }
        self.add("fmov", 0xffff_fc00, 0x1e26_0000, &[wd, sn]);
        self.add("fmov", 0xffff_fc00, 0x1e27_0000, &[sd, wn]);
        self.add("fmov", 0xffff_fc00, 0x9e66_0000, &[xd, dn]);
        self.add("fmov", 0xffff_fc00, 0x9e67_0000, &[dd, xn]);
    }

    fn vectors(&mut self) {
        for &(name, v) in SAME {
            for size in 0..4u32 {
                let allowed = match stem(name) {
                    "mul" | "mla" | "mls" | "shadd" | "srhadd" | "shsub" | "uhadd" | "urhadd" | "uhsub" | "smax" | "smin" | "umax" | "umin" | "sabd" | "saba" | "uabd" | "uaba" | "smaxp" | "sminp"
                    | "umaxp" | "uminp" => size < 3,
                    "sqdmulh" | "sqrdmulh" => size == 1 || size == 2,
                    "pmul" => size == 0,
                    _ => true,
                };
                if !allowed {
                    continue;
                }
                self.add(name, 0xbfe0_fc00, v | size << 22, &[vd, vn, vm]);
                let scalar = match stem(name) {
                    "add" | "sub" | "cmgt" | "cmge" | "cmhi" | "cmhs" | "cmeq" | "cmtst" | "sshl" | "ushl" | "srshl" | "urshl" => size == 3,
                    "sqadd" | "uqadd" | "sqsub" | "uqsub" | "sqshl" | "uqshl" | "sqrshl" | "uqrshl" => true,
                    "sqdmulh" | "sqrdmulh" => true,
                    _ => false,
                };
                if scalar {
                    self.add(name, 0xffe0_fc00, v | size << 22 | 0x5000_0000, &[scalar_d, scalar_n, scalar_m]);
                }
            }
        }
        for &(name, v) in SAME_BITS {
            if name.contains("DOT") { self.add(name, 0xbfe0_fc00, v, &[svd, bvn, bvm]) } else { self.add(name, 0xbfe0_fc00, v, &[bvd, bvn, bvm]) }
        }
        for &(name, v) in SAME_FLOAT {
            self.add(name, 0xbfa0_fc00, v, &[fvd, fvn, fvm]);
            self.add(name, 0xbfe0_fc00, v & !0x0020_c000 | 1 << 22, &[hvd, hvn, hvm]);
            if matches!(stem(name), "fmulx" | "fcmeq" | "frecps" | "frsqrts" | "fcmge" | "facge" | "fcmgt" | "facgt" | "fabd") {
                self.add(name, 0xffa0_fc00, v | 0x5000_0000, &[fscalar_d, fscalar_n, fscalar_m]);
            }
        }
        for &(name, v) in MISC {
            let short = stem(name);
            let versus_zero = short.starts_with("cm");
            let shown = if versus_zero { short.trim_end_matches('0') } else { short };
            for size in 0..4u32 {
                let allowed = match short {
                    "rev64" | "saddlp" | "uaddlp" | "sadalp" | "uadalp" | "cls" | "clz" => size < 3,
                    "rev32" => size < 2,
                    "rev16" | "cnt" => size == 0,
                    "xtn" | "sqxtn" | "sqxtun" | "uqxtn" | "shll" => size < 3,
                    _ => true,
                };
                if !allowed {
                    continue;
                }
                let w = v | size << 22;
                match short {
                    "xtn" | "sqxtn" | "sqxtun" | "uqxtn" => self.both(name, 0xffff_fc00, w, &[vd, wvn]),
                    "shll" => self.both(name, 0xffff_fc00, w, &[wvd, vn, whole_lane]),
                    "saddlp" | "uaddlp" | "sadalp" | "uadalp" => self.add(name, 0xbfff_fc00, w, &[pvd, vn]),
                    _ if versus_zero => self.add(shown, 0xbfff_fc00, w, &[vd, vn, zero]),
                    _ => self.add(name, 0xbfff_fc00, w, &[vd, vn]),
                }
                if versus_zero && size == 3 {
                    self.add(shown, 0xffff_fc00, w | 0x5000_0000, &[dd, dn, zero]);
                } else if matches!(short, "abs" | "neg") && size == 3 || matches!(short, "suqadd" | "usqadd" | "sqabs" | "sqneg") {
                    self.add(name, 0xffff_fc00, w | 0x5000_0000, &[scalar_d, scalar_n]);
                }
            }
        }
        self.add("not", 0xbfff_fc00, NOT.0, &[bvd, bvn]);
        self.add("rbit", 0xbfff_fc00, RBIT_V.0, &[bvd, bvn]);
        for &(name, v) in MISC_FLOAT {
            let short = stem(name);
            match short {
                "fcvtl" => self.both(name, 0xffbf_fc00, v, &[wfvd, nfvn]),
                "fcvtn" => self.both(name, 0xffbf_fc00, v, &[nfvd, wfvn]),
                "fcvtxn" => self.both(name, 0xffff_fc00, v | 1 << 22, &[nfvd, wfvn]),
                "urecpe" | "ursqrte" => self.add(name, 0xbfff_fc00, v, &[fvd, fvn]),
                _ => {
                    let versus_zero = short.starts_with("fcm");
                    let shown = if versus_zero { short.trim_end_matches('0') } else { short };
                    let end: &[Read] = if versus_zero { &[zero_float] } else { &[] };
                    self.add(shown, 0xbfbf_fc00, v, &[&[fvd as Read, fvn], end].concat());
                    self.add(shown, 0xbfff_fc00, v | 0x0058_0000, &[&[hvd as Read, hvn], end].concat());
                    if versus_zero || short.contains("cvt") || matches!(short, "frecpe" | "frsqrte") {
                        self.add(shown, 0xffbf_fc00, v | 0x5000_0000, &[&[fscalar_d as Read, fscalar_n], end].concat());
                    }
                }
            }
        }
        for &(name, v) in Across::ALL {
            let long = name.contains("DLV");
            self.add(name, 0xbf3f_fc00, v, &[if long { across_long_d } else { across_d }, vn]);
        }
        for &(name, v) in AcrossFloat::ALL {
            self.add(name, 0xffff_fc00, v | 1 << 30, &[sd, ssvn]);
        }
        for &(name, v) in Long3::ALL {
            for size in 0..3u32 {
                if name.starts_with("SQDM") && size == 0 || name == "PMULL" && size > 0 {
                    continue;
                }
                let args: [Read; 3] = match () {
                    _ if name.ends_with('W') => [wvd, wvn, vm],
                    _ if name.ends_with("HN") => [vd, wvn, |w| Some(Arg::Vec(field(w, 16, 5), wide_lanes(w)?))],
                    _ => [wvd, vn, vm],
                };
                self.both(name, 0xffe0_fc00, v | size << 22, &args);
            }
        }
        self.both("pmull", 0xffe0_fc00, PMULL.0 | 3 << 22, &[quad_d, d_lanes_n, d_lanes_m]);
        for &(name, v) in ShiftLeft::ALL {
            if name.ends_with("SHLL") {
                self.both(name, 0xff80_fc00, v, &[swvd, snvn, shift_left]);
            } else {
                self.add(name, 0xbf80_fc00, v, &[shvd, shvn, shift_left]);
                if matches!(name, "SHL" | "SLI") {
                    self.add(name, 0xffc0_fc00, v | 0x5040_0000, &[dd, dn, shift_left]);
                }
            }
        }
        for &(name, v) in ShiftRight::ALL {
            let short = stem(name);
            if short.ends_with('n') {
                self.both(name, 0xff80_fc00, v, &[snvd, swvn, shift_right]);
            } else if name.ends_with("FIX") {
                self.add(name, 0xbfe0_fc00, v | 1 << 21, &[shvd, shvn, shift_right]);
                self.add(name, 0xbfc0_fc00, v | 1 << 22, &[shvd, shvn, shift_right]);
            } else {
                self.add(name, 0xbf80_fc00, v, &[shvd, shvn, shift_right]);
                self.add(name, 0xffc0_fc00, v | 0x5040_0000, &[dd, dn, shift_right]);
            }
        }
        for &(name, v) in Permute::ALL {
            self.add(name, 0xbf20_fc00, v, &[vd, vn, vm]);
        }
        self.add("ext", 0xbfe0_8400, 0x2e00_0000, &[bvd, bvn, bvm, ext_first]);
        self.add("tbl", 0xbfe0_9c00, 0x0e00_0000, &[bvd, tables, bvm]);
        self.add("tbx", 0xbfe0_9c00, 0x0e00_1000, &[bvd, tables, bvm]);
        self.add("ld3", 0xbfff_f000, 0x0c40_4000, &[thirds, base]);
        self.add("st3", 0xbfff_f000, 0x0c00_4000, &[thirds, base]);
        self.add("dup", 0xbfe0_fc00, 0x0e00_0400, &[cvd, lane_n]);
        self.add("dup", 0xbfe0_fc00, 0x0e00_0c00, &[cvd, copy_gp_full]);
        self.add("dup", 0xffe0_fc00, 0x5e00_0400, &[copy_scalar, lane_n]);
        self.add("smov", 0xbfe0_fc00, 0x0e00_2c00, &[smov_d, lane_n]);
        self.add("umov", 0xbfe0_fc00, 0x0e00_3c00, &[umov_d, lane_n]);
        self.add("ins", 0xffe0_fc00, 0x4e00_1c00, &[lane_d, copy_gp]);
        self.add("ins", 0xffe0_8400, 0x6e00_0400, &[lane_d, lane_from]);
        self.add("addp", 0xffff_fc00, 0x5ef1_b800, &[dd, |w| Some(Arg::Vec(field(w, 5, 5), Arr::D2))]);
        for (name, v) in [("fmaxnmp", 0x7e30_c800), ("faddp", 0x7e30_d800), ("fmaxp", 0x7e30_f800), ("fminnmp", 0x7eb0_c800), ("fminp", 0x7eb0_f800)] {
            self.add(name, 0xffbf_fc00, v, &[fscalar_d, pairwise_n]);
        }
        for (list, float) in [(LANE_INT, false), (LANE_FLOAT, true)] {
            for &(name, v) in list {
                let by: Read = if float { float_by_lane } else { int_by_lane };
                if name.contains("DOT") {
                    self.add(name, 0xbfc0_f400, v | 2 << 22, &[svd, bvn, dot_by_lane]);
                } else if float {
                    self.add(name, 0xbf80_f400, v | 1 << 23, &[fvd, fvn, by]);
                    self.add(name, 0xff80_f400, v | 0x5080_0000, &[fscalar_d, fscalar_n, by]);
                } else if stem(name).ends_with('l') && stem(name) != "mul" {
                    self.both(name, 0xff00_f400, v, &[wvd, vn, by]);
                } else {
                    self.add(name, 0xbf00_f400, v, &[vd, vn, by]);
                }
            }
        }
        for invert in 0..2u32 {
            let v = 0x0f00_0400 | invert << 29;
            let (set, alter) = [("movi", "orr"), ("mvni", "bic")][invert as usize];
            self.add(set, 0xbff8_9c00, v, &[svd, modified_byte, modified_shift]);
            self.add(alter, 0xbff8_9c00, v | 0x1000, &[svd, modified_byte, modified_shift]);
            self.add(set, 0xbff8_dc00, v | 0x8000, &[hvd, modified_byte, modified_shift]);
            self.add(alter, 0xbff8_dc00, v | 0x9000, &[hvd, modified_byte, modified_shift]);
            self.add(set, 0xbff8_ec00, v | 0xc000, &[svd, modified_byte, modified_ones]);
        }
        self.add("movi", 0xbff8_fc00, 0x0f00_e400, &[bvd, modified_byte]);
        self.add("movi", 0xfff8_fc00, 0x2f00_e400, &[dd, modified_mask]);
        self.add("movi", 0xfff8_fc00, 0x6f00_e400, &[dvd, modified_mask]);
        self.add("fmov", 0xbff8_fc00, 0x0f00_f400, &[svd, modified_float]);
        self.add("fmov", 0xfff8_fc00, 0x6f00_f400, &[dvd, modified_float]);
        for &(name, v) in Crypto2::ALL {
            let args: [Read; 2] = if name.starts_with("AES") {
                [bbvd, bbvn]
            } else if v == SHA1H.0 {
                [sd, sn]
            } else if v == SHA512SU0.0 {
                [ddvd, ddvn]
            } else {
                [ssvd, ssvn]
            };
            self.add(name, 0xffff_fc00, v, &args);
        }
        for &(name, v) in Logic4::ALL {
            self.add(name, 0xffe0_8000, v, &[bbvd, bbvn, bbvm, bbva]);
        }
        for &(name, v) in Crypto3::ALL {
            let args: [Read; 3] = match name {
                "SHA1C" | "SHA1P" | "SHA1M" => [qd, sn, ssvm],
                "SHA256H" | "SHA256H2" => [qd, qn, ssvm],
                "SHA512H" | "SHA512H2" => [qd, qn, ddvm],
                "SHA512SU1" => [ddvd, ddvn, ddvm],
                _ => [ssvd, ssvn, ssvm],
            };
            self.add(name, 0xffe0_fc00, v, &args);
        }
    }
}

const BUCKET: u32 = 21;
static FORMS: LazyLock<(Vec<Form>, Vec<Vec<u16>>)> = LazyLock::new(|| {
    let mut t = Table::default();
    t.integers();
    t.control();
    t.memory();
    t.floats();
    t.vectors();
    let mut buckets = vec![vec![]; 1 << (32 - BUCKET)];
    for (i, f) in t.0.iter().enumerate() {
        for (top, bucket) in buckets.iter_mut().enumerate() {
            if (top as u32) << BUCKET & f.mask == f.value & u32::MAX << BUCKET {
                bucket.push(i as u16);
            }
        }
    }
    (t.0, buckets)
});

pub fn find(word: u32) -> impl Iterator<Item = &'static Form> {
    let (forms, buckets) = &*FORMS;
    buckets[(word >> BUCKET) as usize].iter().map(|i| &forms[*i as usize]).filter(move |f| word & f.mask == f.value)
}
pub fn shapes() -> impl Iterator<Item = (&'static str, u32, u32)> {
    FORMS.0.iter().map(|f| (f.name, f.mask, f.value))
}
