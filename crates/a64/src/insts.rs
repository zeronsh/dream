use crate::abi::Reg;
use crate::imm;
use crate::op::*;

#[derive(Default)]
pub struct Word(pub u32);
impl Encode for Word {
    #[inline(always)]
    fn word(&mut self, w: u32) {
        self.0 = w;
    }
}

pub trait Encode {
    fn word(&mut self, w: u32);
    #[inline]
    fn alu(&mut self, o: Alu, w: Width, d: Reg, n: Reg, m: Reg) {
        self.word(o.0 | w.sf() | m.enc() << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn alu_shift(&mut self, o: Alu, w: Width, d: Reg, n: Reg, m: Reg, shift: Shift, amount: u32) {
        debug_assert!(amount < w.bits());
        self.word(o.0 | w.sf() | (shift as u32) << 22 | m.enc() << 16 | amount << 10 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn alu_extend(&mut self, o: Alu, w: Width, d: Reg, n: Reg, m: Reg, extend: Extend, amount: u32) {
        debug_assert!(amount <= 4 && o.0 & 0x1f00_0000 == 0x0b00_0000);
        self.word(o.0 | w.sf() | 1 << 21 | m.enc() << 16 | (extend as u32) << 13 | amount << 10 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn alu_imm12(&mut self, o: Alu, w: Width, d: Reg, n: Reg, field: u32) {
        debug_assert!(field < 1 << 13);
        self.word(o.0 & 0x6000_0000 | 0x1100_0000 | w.sf() | field << 10 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn logic_field(&mut self, o: Alu, w: Width, d: Reg, n: Reg, field: u32) {
        debug_assert!(field < 1 << 13);
        self.word(o.0 & 0x6000_0000 | 0x1200_0000 | w.sf() | field << 10 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn mov(&mut self, w: Width, d: Reg, s: Reg) {
        self.word(0x2a00_03e0 | w.sf() | s.enc() << 16 | d.enc());
    }
    fn mov_sp(&mut self, d: Reg, s: Reg) {
        self.word(0x9100_0000 | s.enc() << 5 | d.enc());
    }
    #[inline]
    fn movz(&mut self, w: Width, d: Reg, v: u16, shift: u32) {
        self.word(0x5280_0000 | w.sf() | shift / 16 << 21 | (v as u32) << 5 | d.enc());
    }
    #[inline]
    fn movn(&mut self, w: Width, d: Reg, v: u16, shift: u32) {
        self.word(0x1280_0000 | w.sf() | shift / 16 << 21 | (v as u32) << 5 | d.enc());
    }
    #[inline]
    fn movk(&mut self, w: Width, d: Reg, v: u16, shift: u32) {
        self.word(0x7280_0000 | w.sf() | shift / 16 << 21 | (v as u32) << 5 | d.enc());
    }
    #[inline]
    fn mov_imm(&mut self, d: Reg, v: u64) {
        if v <= 0xffff {
            return self.movz(Width::W, d, v as u16, 0);
        }
        if !v <= 0xffff {
            return self.movn(Width::X, d, !v as u16, 0);
        }
        self.mov_wide(d, v);
    }
    fn mov_wide(&mut self, d: Reg, v: u64) {
        let (w, n) = if v >> 32 == 0 { (Width::W, 2) } else { (Width::X, 4) };
        let part = |k: u32| (v >> (16 * k)) as u16;
        let zeros = (0..n).filter(|k| part(*k) == 0).count();
        let ones = (0..n).filter(|k| part(*k) == 0xffff).count() as u32;
        if (zeros as u32).max(ones) + 1 < n
            && let Some(field) = imm::logical(v, w.bits())
        {
            return self.logic_field(ORR, w, d, Reg::ZR, field);
        }
        let inverted = ones > zeros as u32;
        let skipped = if inverted { 0xffff } else { 0 };
        let mut first = true;
        for k in 0..n {
            let p = part(k);
            if p == skipped {
                continue;
            }
            match (first, inverted) {
                (true, true) => self.movn(w, d, !p, 16 * k),
                (true, false) => self.movz(w, d, p, 16 * k),
                _ => self.movk(w, d, p, 16 * k),
            }
            first = false;
        }
        if first {
            self.movn(w, d, 0, 0);
        }
    }

    #[inline]
    fn wide3(&mut self, o: Wide3, d: Reg, n: Reg, m: Reg) {
        self.word(o.0 | m.enc() << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn mul4(&mut self, o: Mul4, w: Width, d: Reg, n: Reg, m: Reg, a: Reg) {
        self.word(o.0 | w.sf() | m.enc() << 16 | a.enc() << 10 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn alu2(&mut self, o: Alu2, w: Width, d: Reg, n: Reg) {
        self.word(o.0 | w.sf() | n.enc() << 5 | d.enc());
    }
    fn rev(&mut self, w: Width, d: Reg, n: Reg) {
        self.word(0x5ac0_0800 | w.sf() | (w as u32) << 10 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn bits(&mut self, o: Bits, w: Width, d: Reg, n: Reg, rotate: u32, last: u32) {
        debug_assert!(rotate < w.bits() && last < w.bits());
        self.word(o.0 | w.sf() | (w as u32) << 22 | rotate << 16 | last << 10 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn lsl(&mut self, w: Width, d: Reg, n: Reg, by: u32) {
        self.bits(UBFM, w, d, n, w.bits().wrapping_sub(by) & (w.bits() - 1), w.bits() - 1 - by);
    }
    #[inline]
    fn lsr(&mut self, w: Width, d: Reg, n: Reg, by: u32) {
        self.bits(UBFM, w, d, n, by, w.bits() - 1);
    }
    #[inline]
    fn asr(&mut self, w: Width, d: Reg, n: Reg, by: u32) {
        self.bits(SBFM, w, d, n, by, w.bits() - 1);
    }
    #[inline]
    fn field(&mut self, o: Bits, w: Width, d: Reg, n: Reg, at: u32, len: u32) {
        self.bits(o, w, d, n, at, at + len - 1);
    }
    #[inline]
    fn insert_bits(&mut self, w: Width, d: Reg, n: Reg, at: u32, len: u32) {
        self.bits(BFM, w, d, n, w.bits().wrapping_sub(at) & (w.bits() - 1), len - 1);
    }
    #[inline]
    fn extr(&mut self, w: Width, d: Reg, n: Reg, m: Reg, by: u32) {
        self.word(0x1380_0000 | w.sf() | (w as u32) << 22 | m.enc() << 16 | by << 10 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn sel(&mut self, o: Sel, w: Width, d: Reg, n: Reg, m: Reg, c: Cond) {
        self.word(o.0 | w.sf() | m.enc() << 16 | (c as u32) << 12 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn cset(&mut self, d: Reg, c: Cond) {
        self.sel(CSINC, Width::W, d, Reg::ZR, Reg::ZR, c.negate());
    }
    #[inline]
    fn ccmp(&mut self, o: Ccmp, w: Width, n: Reg, m: Reg, flags: u32, c: Cond) {
        self.word(o.0 | w.sf() | m.enc() << 16 | (c as u32) << 12 | n.enc() << 5 | flags);
    }
    #[inline]
    fn ccmp_imm(&mut self, o: Ccmp, w: Width, n: Reg, v: u32, flags: u32, c: Cond) {
        debug_assert!(v < 32);
        self.word(o.0 | w.sf() | v << 16 | (c as u32) << 12 | 1 << 11 | n.enc() << 5 | flags);
    }

    #[inline]
    fn load(&mut self, a: Access, t: Reg, m: Mem) {
        let w = 0x3800_0000 | a.0 | t.enc();
        let near = |off: i32| {
            debug_assert!((-256..256).contains(&off), "offset {off} does not fit");
            (off as u32 & 0x1ff) << 12
        };
        self.word(match m {
            Mem::Off(b, off) if a.scaled(off as i64) => w | 0x0100_0000 | (off as u32 >> a.log2()) << 10 | b.enc() << 5,
            Mem::Off(b, off) => w | near(off) | b.enc() << 5,
            Mem::Post(b, off) => w | 0x400 | near(off) | b.enc() << 5,
            Mem::Pre(b, off) => w | 0xc00 | near(off) | b.enc() << 5,
            Mem::Index(b, i, extend, scaled) => w | 0x0020_0800 | i.enc() << 16 | (extend as u32) << 13 | (scaled as u32) << 12 | b.enc() << 5,
        });
    }
    #[inline]
    fn store(&mut self, a: Access, t: Reg, m: Mem) {
        self.load(a, t, m);
    }
    #[inline]
    fn pair(&mut self, p: Pair, t: Reg, u: Reg, m: Mem) {
        let (b, off, mode) = match m {
            Mem::Off(b, off) => (b, off, 0x0100_0000),
            Mem::Post(b, off) => (b, off, 0x0080_0000),
            Mem::Pre(b, off) => (b, off, 0x0180_0000),
            Mem::Index(..) => unreachable!("pairs have no index"),
        };
        let k = off >> p.log2();
        debug_assert!(k << p.log2() == off && (-64..64).contains(&k), "offset {off} does not fit");
        self.word(p.0 | mode | (k as u32 & 0x7f) << 15 | u.enc() << 10 | b.enc() << 5 | t.enc());
    }
    fn zero_line(&mut self, at: Reg) {
        self.word(0xd50b_7420 | at.enc());
    }
    fn prefetch(&mut self, hint: u32, m: Mem) {
        self.load(PRFM, Reg(hint as u8), m);
    }

    #[inline]
    fn rmw(&mut self, o: Rmw, log2: u32, acquire: bool, release: bool, s: Reg, t: Reg, b: Reg) {
        self.word(o.0 | log2 << 30 | (acquire as u32) << 23 | (release as u32) << 22 | s.enc() << 16 | b.enc() << 5 | t.enc());
    }
    #[inline]
    fn cas(&mut self, log2: u32, acquire: bool, release: bool, s: Reg, t: Reg, b: Reg) {
        self.word(0x08a0_7c00 | log2 << 30 | (acquire as u32) << 22 | (release as u32) << 15 | s.enc() << 16 | b.enc() << 5 | t.enc());
    }
    fn casp(&mut self, w: Width, acquire: bool, release: bool, s: Reg, t: Reg, b: Reg) {
        debug_assert!(s.0 & 1 == 0 && t.0 & 1 == 0);
        self.word(0x0820_7c00 | (w as u32) << 30 | (acquire as u32) << 22 | (release as u32) << 15 | s.enc() << 16 | b.enc() << 5 | t.enc());
    }
    #[inline]
    fn sync(&mut self, o: Sync, log2: u32, t: Reg, b: Reg) {
        self.word(o.0 | log2 << 30 | b.enc() << 5 | t.enc());
    }
    fn store_exclusive(&mut self, o: StoreX, log2: u32, status: Reg, t: Reg, b: Reg) {
        self.word(o.0 | log2 << 30 | status.enc() << 16 | b.enc() << 5 | t.enc());
    }
    fn barrier(&mut self, b: Barrier) {
        self.word(b.0);
    }

    fn br(&mut self, r: Reg) {
        self.word(0xd61f_0000 | r.enc() << 5);
    }
    fn blr(&mut self, r: Reg) {
        self.word(0xd63f_0000 | r.enc() << 5);
    }
    fn ret(&mut self) {
        self.word(0xd65f_03c0);
    }
    fn brk(&mut self, v: u32) {
        debug_assert!(v < 1 << 16);
        self.word(0xd420_0000 | v << 5);
    }
    fn svc(&mut self, v: u32) {
        self.word(0xd400_0001 | v << 5);
    }
    fn nop(&mut self) {
        self.word(0xd503_201f);
    }
    fn yield_(&mut self) {
        self.word(0xd503_203f);
    }
    fn mrs(&mut self, d: Reg, s: SysReg) {
        self.word(0xd520_0000 | s.0 | d.enc());
    }
    fn msr(&mut self, s: SysReg, r: Reg) {
        self.word(0xd500_0000 | s.0 | r.enc());
    }

    #[inline]
    fn fp3(&mut self, o: Fp3, double: bool, d: Reg, n: Reg, m: Reg) {
        self.word(o.0 | (double as u32) << 22 | m.enc() << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn fp2(&mut self, o: Fp2, double: bool, d: Reg, n: Reg) {
        self.word(o.0 | (double as u32) << 22 | n.enc() << 5 | d.enc());
    }
    fn fcvt_from_half(&mut self, double: bool, d: Reg, n: Reg) {
        self.word(0x1ee2_4000 | (double as u32) << 15 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn fp4(&mut self, o: Fp4, double: bool, d: Reg, n: Reg, m: Reg, a: Reg) {
        self.word(o.0 | (double as u32) << 22 | m.enc() << 16 | a.enc() << 10 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn fcmp(&mut self, double: bool, n: Reg, m: Reg) {
        self.word(0x1e20_2000 | (double as u32) << 22 | m.enc() << 16 | n.enc() << 5);
    }
    #[inline]
    fn fcmp_zero(&mut self, double: bool, n: Reg) {
        self.word(0x1e20_2008 | (double as u32) << 22 | n.enc() << 5);
    }
    fn fccmp(&mut self, double: bool, n: Reg, m: Reg, flags: u32, c: Cond) {
        self.word(0x1e20_0400 | (double as u32) << 22 | m.enc() << 16 | (c as u32) << 12 | n.enc() << 5 | flags);
    }
    #[inline]
    fn fcsel(&mut self, double: bool, d: Reg, n: Reg, m: Reg, c: Cond) {
        self.word(FCSEL.0 | (double as u32) << 22 | m.enc() << 16 | (c as u32) << 12 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn fmov_imm(&mut self, double: bool, d: Reg, field: u32) {
        self.word(0x1e20_1000 | (double as u32) << 22 | field << 13 | d.enc());
    }
    #[inline]
    fn to_int(&mut self, o: ToInt, w: Width, double: bool, d: Reg, n: Reg) {
        self.word(o.0 | w.sf() | (double as u32) << 22 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn from_int(&mut self, o: FromInt, w: Width, double: bool, d: Reg, n: Reg) {
        self.word(o.0 | w.sf() | (double as u32) << 22 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn fmov(&mut self, w: Width, d: Reg, s: Reg) {
        let wide = w.sf() | (w as u32) << 22;
        match (d.is_vec(), s.is_vec()) {
            (true, false) => self.word(0x1e27_0000 | wide | s.enc() << 5 | d.enc()),
            (false, true) => self.word(0x1e26_0000 | wide | s.enc() << 5 | d.enc()),
            (true, true) => self.fp2(FMOV_S, w == Width::X, d, s),
            (false, false) => self.mov(w, d, s),
        }
    }

    #[inline]
    fn v3(&mut self, o: Vec3, arr: Arr, d: Reg, n: Reg, m: Reg) {
        self.word(lanes(o.0, o.1, arr) | m.enc() << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn v2(&mut self, o: Vec2, arr: Arr, d: Reg, n: Reg) {
        let mut w = lanes(o.0, o.1, arr);
        if matches!(o, FCVTN | FCVTL) {
            w = o.0 | arr.q() | (arr.size() - 1) << 22;
        } else if o.1 == Lanes::Float && arr.size() == 1 {
            w |= 0x0018_0000;
        }
        self.word(w | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn s3(&mut self, o: Vec3, lane_log2: u32, d: Reg, n: Reg, m: Reg) {
        self.word(lanes(o.0, o.1, Arr::new(lane_log2, true)) | 1 << 28 | m.enc() << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn s2(&mut self, o: Vec2, lane_log2: u32, d: Reg, n: Reg) {
        self.word(lanes(o.0, o.1, Arr::new(lane_log2, true)) | 1 << 28 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn vmov(&mut self, d: Reg, s: Reg) {
        self.word(0x4ea0_1c00 | s.enc() << 16 | s.enc() << 5 | d.enc());
    }
    #[inline]
    fn across(&mut self, o: Across, arr: Arr, d: Reg, n: Reg) {
        self.word(o.0 | arr.q() | arr.size() << 22 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn across_float(&mut self, o: AcrossFloat, d: Reg, n: Reg) {
        self.word(o.0 | Arr::S4.q() | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn long3(&mut self, o: Long3, narrow: Arr, d: Reg, n: Reg, m: Reg) {
        self.word(o.0 | narrow.q() | narrow.size() << 22 | m.enc() << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn v_shl(&mut self, o: ShiftLeft, arr: Arr, d: Reg, n: Reg, by: u32) {
        let bits = 8 << arr.size();
        debug_assert!(by < bits);
        self.word(o.0 | arr.q() | (bits + by) << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn v_shr(&mut self, o: ShiftRight, arr: Arr, d: Reg, n: Reg, by: u32) {
        let bits = 8 << arr.size();
        debug_assert!((1..=bits).contains(&by));
        self.word(o.0 | arr.q() | (2 * bits - by) << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn permute(&mut self, o: Permute, arr: Arr, d: Reg, n: Reg, m: Reg) {
        self.word(o.0 | arr.q() | arr.size() << 22 | m.enc() << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn ext(&mut self, full: bool, d: Reg, n: Reg, m: Reg, first: u32) {
        debug_assert!(first < if full { 16 } else { 8 });
        self.word(0x2e00_0000 | (full as u32) << 30 | m.enc() << 16 | first << 11 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn tbl(&mut self, full: bool, keep: bool, d: Reg, first: Reg, tables: u32, m: Reg) {
        debug_assert!((1..=4).contains(&tables));
        self.word(0x0e00_0000 | (full as u32) << 30 | m.enc() << 16 | (tables - 1) << 13 | (keep as u32) << 12 | first.enc() << 5 | d.enc());
    }
    #[inline]
    fn ld3(&mut self, arr: Arr, first: Reg, b: Reg) {
        self.word(0x0c40_4000 | arr.q() | arr.size() << 10 | b.enc() << 5 | first.enc());
    }
    #[inline]
    fn dup(&mut self, arr: Arr, d: Reg, s: Reg) {
        let form = if s.is_vec() { 0x0e00_0400 } else { 0x0e00_0c00 };
        self.word(form | arr.q() | 1 << (16 + arr.size()) | s.enc() << 5 | d.enc());
    }
    #[inline]
    fn dup_lane(&mut self, arr: Arr, d: Reg, n: Reg, lane: u32) {
        self.word(0x0e00_0400 | arr.q() | pick(arr.size(), lane) << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn s_dup_lane(&mut self, lane_log2: u32, d: Reg, n: Reg, lane: u32) {
        self.word(0x5e00_0400 | pick(lane_log2, lane) << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn umov(&mut self, lane_log2: u32, d: Reg, n: Reg, lane: u32) {
        self.word(0x0e00_3c00 | ((lane_log2 == 3) as u32) << 30 | pick(lane_log2, lane) << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn smov(&mut self, w: Width, lane_log2: u32, d: Reg, n: Reg, lane: u32) {
        self.word(0x0e00_2c00 | (w as u32) << 30 | pick(lane_log2, lane) << 16 | n.enc() << 5 | d.enc());
    }
    #[inline]
    fn ins(&mut self, lane_log2: u32, d: Reg, lane: u32, s: Reg) {
        self.word(0x4e00_1c00 | pick(lane_log2, lane) << 16 | s.enc() << 5 | d.enc());
    }
    #[inline]
    fn ins_lane(&mut self, lane_log2: u32, d: Reg, lane: u32, s: Reg, from: u32) {
        self.word(0x6e00_0400 | pick(lane_log2, lane) << 16 | (from << lane_log2) << 11 | s.enc() << 5 | d.enc());
    }
    #[inline]
    fn movi(&mut self, full: bool, d: Reg, m: imm::Modified) {
        let high = m.byte as u32 >> 5;
        self.word(0x0f00_0400 | (full as u32) << 30 | (m.invert as u32) << 29 | high << 16 | m.mode << 12 | (m.byte as u32 & 31) << 5 | d.enc());
    }
    fn v_fmov_imm(&mut self, arr: Arr, d: Reg, field: u32) {
        let double = (arr.size() == 3) as u32;
        self.word(0x0f00_f400 | arr.q() | double << 29 | (field >> 5) << 16 | (field & 31) << 5 | d.enc());
    }
    fn s_by_lane(&mut self, o: ByLane, double: bool, d: Reg, n: Reg, m: Reg, lane: u32) {
        self.by_lane(ByLane(o.0 | 0x1000_0000, o.1), Arr::new(2 + double as u32, true), d, n, m, lane);
    }
    fn by_lane(&mut self, o: ByLane, arr: Arr, d: Reg, n: Reg, m: Reg, lane: u32) {
        let size = arr.size();
        let (field, room) = match (o.1, size) {
            (Lanes::Float, 1) => (0, 4),
            (_, 1) => (1 << 22, 4),
            (_, 2) => (2 << 22, 5),
            _ => (3 << 22, 5),
        };
        debug_assert!(m.enc() < 1 << room);
        let index = match size {
            1 => (lane & 4) << 9 | (lane & 3) << 20,
            2 => (lane & 2) << 10 | (lane & 1) << 21,
            _ => lane << 11,
        };
        self.word(o.0 | arr.q() | field | index | m.enc() << 16 | n.enc() << 5 | d.enc());
    }
    fn crypto2(&mut self, o: Crypto2, d: Reg, n: Reg) {
        self.word(o.0 | n.enc() << 5 | d.enc());
    }
    fn crypto3(&mut self, o: Crypto3, d: Reg, n: Reg, m: Reg) {
        self.word(o.0 | m.enc() << 16 | n.enc() << 5 | d.enc());
    }
    fn logic4(&mut self, o: Logic4, d: Reg, n: Reg, m: Reg, a: Reg) {
        self.word(o.0 | m.enc() << 16 | a.enc() << 10 | n.enc() << 5 | d.enc());
    }
    fn multi(&mut self, o: Multi, arr: Arr, first: Reg, b: Reg, post: Option<Reg>) {
        self.word(o.0 | arr.q() | arr.size() << 10 | advance(post) | b.enc() << 5 | first.enc());
    }
    fn one_lane(&mut self, o: OneLane, lane_log2: u32, t: Reg, lane: u32, b: Reg, post: Option<Reg>) {
        let (form, index) = match lane_log2 {
            0 => (0, lane),
            1 => (0x4000, lane << 1),
            2 => (0x8000, lane << 2),
            _ => (0x8400, lane << 3),
        };
        self.word(o.0 | form | (index >> 3) << 30 | (index & 7) << 10 | advance(post) | b.enc() << 5 | t.enc());
    }
}

#[inline(always)]
fn lanes(o: u32, kind: Lanes, arr: Arr) -> u32 {
    let w = o | arr.q();
    match kind {
        Lanes::Bits => w,
        Lanes::Int => w | arr.size() << 22,
        Lanes::Float if arr.size() == 1 => half(w),
        Lanes::Float => w | ((arr.size() == 3) as u32) << 22,
    }
}
#[cold]
fn half(w: u32) -> u32 {
    if w & 0x400 != 0 { w & !0x0020_c000 | 1 << 22 } else { w | 1 << 22 }
}
#[inline(always)]
fn pick(lane_log2: u32, lane: u32) -> u32 {
    debug_assert!(lane < 16 >> lane_log2);
    (lane * 2 + 1) << lane_log2
}
fn advance(post: Option<Reg>) -> u32 {
    post.map_or(0, |r| 1 << 23 | r.enc() << 16)
}
