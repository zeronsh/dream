use crate::abi::Reg;
use crate::imm;
use crate::op::*;

pub trait Encode {
    fn word(&mut self, w: u32);

    #[inline]
    fn rrr(&mut self, o: Rrr, d: Reg, s: Reg, t: Reg) {
        self.word(o.0 | d.enc() << 7 | s.enc() << 15 | t.enc() << 20);
    }
    #[inline]
    fn rr(&mut self, o: Rr, d: Reg, s: Reg) {
        self.word(o.0 | d.enc() << 7 | s.enc() << 15);
    }
    #[inline]
    fn rrrr(&mut self, o: Rrrr, d: Reg, s: Reg, t: Reg, r: Reg) {
        self.word(o.0 | d.enc() << 7 | s.enc() << 15 | t.enc() << 20 | r.enc() << 27);
    }
    #[inline]
    fn rri(&mut self, o: Rri, d: Reg, s: Reg, v: i32) {
        debug_assert!(imm::fits12(v as i64), "{v} does not fit");
        self.word(o.0 | d.enc() << 7 | s.enc() << 15 | (v as u32) << 20);
    }
    #[inline]
    fn shift(&mut self, o: Shift, d: Reg, s: Reg, by: u32) {
        debug_assert!(by < 64);
        self.word(o.0 | d.enc() << 7 | s.enc() << 15 | by << 20);
    }
    #[inline]
    fn load(&mut self, o: Load, d: Reg, base: Reg, off: i32) {
        debug_assert!(imm::fits12(off as i64), "offset {off} does not fit");
        self.word(o.0 | d.enc() << 7 | base.enc() << 15 | (off as u32) << 20);
    }
    #[inline]
    fn store(&mut self, o: Store, t: Reg, base: Reg, off: i32) {
        debug_assert!(imm::fits12(off as i64), "offset {off} does not fit");
        self.word(o.0 | t.enc() << 20 | base.enc() << 15 | imm::store_field(off));
    }
    #[inline]
    fn amo(&mut self, o: Amo, d: Reg, t: Reg, base: Reg) {
        self.word(o.0 | d.enc() << 7 | t.enc() << 20 | base.enc() << 15);
    }
    #[inline]
    fn plain(&mut self, o: Fence) {
        self.word(o.0);
    }
    fn lui(&mut self, d: Reg, pages: i32) {
        self.word(LUI.0 | d.enc() << 7 | (pages as u32) << 12);
    }
    fn csr(&mut self, o: Rri, d: Reg, csr: u32, s: Reg) {
        self.word(o.0 | d.enc() << 7 | s.enc() << 15 | csr << 20);
    }
    #[inline]
    fn mov(&mut self, d: Reg, s: Reg) {
        self.rri(ADDI, d, s, 0);
    }
    #[inline]
    fn fmov(&mut self, d: Reg, s: Reg) {
        self.rrr(FSGNJ_D, d, s, s);
    }
    fn jr(&mut self, r: Reg) {
        self.rri(JALR, Reg::ZERO, r, 0);
    }
    fn call_reg(&mut self, r: Reg) {
        self.rri(JALR, Reg::RA, r, 0);
    }
    fn ret(&mut self) {
        self.jr(Reg::RA);
    }
    fn mov_imm(&mut self, d: Reg, v: i64) {
        let steps = imm::steps(v);
        let mut from = Reg::ZERO;
        for s in steps.iter() {
            match *s {
                imm::Step::Lui(pages) => self.lui(d, pages),
                imm::Step::Addi(v) => self.rri(ADDI, d, from, v),
                imm::Step::Addiw(v) => self.rri(ADDIW, d, from, v),
                imm::Step::Slli(by) => self.shift(SLLI, d, from, by),
                imm::Step::Srli(by) => self.shift(SRLI, d, from, by),
            }
            from = d;
        }
    }
}
