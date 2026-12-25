use super::*;

const ANY: &[&str] = &[
    "@A @A a k K", "@A @A a k b", "@A b @A a k", "@A @A a k @A b K",
    "add a 0", "add sub k a K", "add not a k", "add a a", "add a neg b", "add not a a", "add sub a b b", "add sub k a b",
    "add mul a k mul a K", "add shl a n mul a k", "sub shl a n a", "add mul a b mul a c", "sub mul a b mul c b", "sub mul b a mul a c", "add mul b a mul c a",
    "sub a a", "sub a k", "sub 0 a", "sub -1 a", "sub k add a K", "sub k sub K a", "sub k neg a", "sub a neg b", "sub a sub a b", "sub a sub b c",
    "sub a add a b", "sub a add b a", "sub a add b k", "sub add a k add a K", "sub add a k b", "sub add a k add b K", "sub add a b a", "sub add a b b",
    "sub add a b add a c", "sub add a b add c a", "sub add b a add a c", "sub add b a add c a", "sub sub a b a", "sub a and a k", "sub a shl lshr a n n",
    "mul a 0", "mul a 1", "mul a -1", "mul a p", "mul neg a k", "mul shl a n k", "mul add a k K", "mul shl 1 b a", "mul a shl 1 b", "mul neg a neg b", "mul neg a b",
    "and a 0", "and a -1", "and or a k K", "and or a hi low", "and xor a hi low", "and xor a k K", "and or a hi hi", "and ashr a n rest", "and ashr a n k", "and a not a", "and a not b",
    "and a or a b", "and a or b a", "and and a b a", "and lshr a n rest", "andnot a a", "andnot a k", "andnot 0 a", "andnot a not b", "andnot not a b",
    "or a 0", "or a -1", "or and a low hi", "or and a k K", "or or a k k", "or or shl a n low low", "or a not a", "or a and a b", "or a and b a", "or a or a b", "or or a b b",
    "or shl a n lshr a n'", "or lshr a n' shl a n", "or lshr a n shl a n'", "or shl a n lshr a n2", "or shl a b lshr a neg b", "or shl a b lshr a sub w b", "or shl a neg b lshr a b",
    "or shl a sub wz b lshr a b", "or shl a b lshr a c", "or and a c andnot b c", "or and c a andnot b c", "or andnot b c and a c", "or and a b andnot b c",
    "xor a a", "xor a 0", "xor a -1", "xor not a k", "xor xor a b b", "xor a xor a b", "xor not a b", "xor and a b or a b", "xor or a b and b a", "xor and a b or b c",
    "or and a b and a c", "xor and a b and a c", "xor and b a and c a", "or and a b and a k", "xor xor and a b and a c and b c", "or or and a b and a c and b c",
    "or and a b and c or a b", "or and a b and c xor a b", "xor and a b and c xor a b", "xor and a b and c or a b", "add and a b and c xor a b", "or and or a b c and b a",
    "@S a and b wm", "@S a add b wz", "@S a sub wz b", "@S a sub k b", "@S a 0", "@S a wn", "@S 0 a", "@S -1 a", "@S @S a n n2", "@S @S a n n", "@S a n",
    "rotl a neg b", "rotr a neg b", "rotr a n", "rotl rotl a n n2", "rotl rotr a n n2",
    "shl lshr a n n", "shl ashr a n n", "lshr shl a n n", "ashr shl a n n", "ashr ashr a n n2", "shl shl a n n2", "lshr shl a n n2", "shl lshr a n n2", "shl ashr a n n2", "lshr lshr a n n2",
    "shl and a k n", "shl or a k n", "shl xor a k n", "shl add a k n", "lshr and a k n", "lshr or a k n", "lshr xor a k n", "ashr and a k n", "ashr u n",
    "@M a a", "@M u -1", "@M u imin", "@M a b", "@M lshr a n rest", "@Q a 0", "@Q u k", "@Q a a", "@Q u u2", "@Q lshr a n lshr b n", "uaddsat or a imin or b imin", "usubsat lshr a n imin", "usubsat u imin",
    "ssubsat ashr a 2 ashr b 2", "saddsat ashr a 2 ashr b 2",
    "sub or a b lshr xor a b 1", "sub or a b lshr xor b a 1", "sub or a b lshr xor a b 2", "sub or a b lshr xor a c 1", "sub or a b ashr xor a b 1",
    "smulhi a 0", "umulhi a 0", "umulhi a 1", "umulhi a p", "umulhi a b", "smulhi a k",
    "neg neg a", "not not a", "bswap bswap a", "bitrev bitrev a", "abs abs a", "neg sub a b", "neg not a", "neg add a k", "neg mul a k", "not neg a", "not add a k", "abs neg a", "abs u",
    "popcnt lshr a n", "clz lshr a n", "ctz shl a n",
    "sel @C a b a b", "sel @C a b b a", "sel @C a b c a", "sel @C k K a b", "sel not @C a b a b", "sel @C a b sel @C a b a c b",
];

const SCALAR: &[&str] = &[
    "sub a mul udiv a d d", "sub a mul d udiv a d", "sub a mul sdiv a d d", "sub a mul d sdiv a d", "sub a mul sdiv a e e", "sub a mul udiv a e e",
    "mul zext.T x a", "mul a zext.T x", "add zext.T x a", "sub a zext.T x",
    "and zext.T an nm", "and zext.T an nmh", "and zext.T an k", "and sext.T an nm", "and sext.T an k", "and zext.T x k", "or zext.T an k",
    "or shl a 8 lshr a 8", "or or shl a 24 shl and a 65280 8 or and lshr a 8 65280 lshr a 24", "or or or shl a 24 and shl a 8 16711680 and lshr a 8 65280 lshr a 24",
    "or or shl trunc.T aw 24 shl and trunc.T aw 65280 8 or and lshr trunc.T aw 8 65280 lshr trunc.T aw 24", "or or shl a 24 shl a 8 lshr a 24",
    "or shl zext.T an 8 lshr zext.T an 8", "or and shl a 8 65280 and lshr a 8 255", "or shl and a 255 8 and lshr a 8 255",
    "or or or shl a 56 shl and a 65280 40 or shl and a 16711680 24 shl and a 4278190080 8 or or and lshr a 8 4278190080 and lshr a 24 16711680 or and lshr a 40 65280 lshr a 56",
    "ashr shl sext.T an sx sx", "ashr shl a sx sx", "ashr shl zext.T an sx sx", "lshr shl a sx sx", "ashr shl ashr a sx sx sx",
    "udiv a shl 1 b", "urem a shl 1 b", "udiv a d", "urem a d", "udiv d a'", "sdiv a d", "srem a d", "sdiv u d", "srem u d", "sdiv a' a'", "udiv a' a'", "urem a' a'",
    "udiv udiv a e e2", "udiv udiv a 3 5", "udiv lshr a n e", "urem lshr a n e", "udiv and a low e", "udiv a e", "urem a e", "udiv a hie", "urem a hie", "udiv a p", "urem a p", "udiv a 1", "urem a 1",
    "sdiv a e", "srem a e", "sdiv a -e", "srem a -e", "sdiv a pp", "srem a pp", "sdiv a np", "srem a np", "sdiv a imin", "srem a imin", "sdiv s -1", "srem s -1", "sdiv a 1", "srem a 1",
    "udiv and a 4294967295 or and b 4294967295 1", "urem and a 4294967295 or and b 65535 1", "udiv zext.T an or zext.T bn 1", "udiv lshr a n lshr or a imin 2",
    "neg zext.T x", "neg sext.T x", "not sext.T x", "abs sext.T x", "popcnt zext.T an", "popcnt zext.T x", "ctz zext.T an", "clz zext.T an",
    "zext.W trunc.N a", "zext.T trunc.N a", "zext.T trunc.N aw", "sext.T trunc.N a", "sext.W trunc.N a", "zext.T trunc.1 a", "sext.T trunc.1 a", "zext.W zext.T an", "sext.W zext.T an", "sext.W sext.T an", "zext.W sext.T an",
    "zext.W add and a low K", "zext.W add lshr a 1 7", "zext.W add lshr a 2 k", "zext.W sub or a k k", "zext.W sub or a 7 5", "zext.W mul and a 7 5", "zext.W mul lshr a n 3", "zext.W add a k",
    "zext.W and trunc.T aw k", "zext.W and trunc.T aw nm", "sext.T trunc.N ashr a sx", "sext.T trunc.N ashr a n", "sext.W add ashr a 2 7", "sext.W add ashr a 2 -3", "sext.W mul ashr a 4 5", "sext.W mul ashr a 4 -5", "sext.W add a k", "sext.W lshr a 1",
    "trunc.N zext.T an", "trunc.N sext.T an", "trunc.N zext.W an", "trunc.N sext.W a", "trunc.N zext.W a", "trunc.T zext.W an", "trunc.T sext.W an", "trunc.N trunc.T aw", "trunc.1 zext.T x", "trunc.1 sext.T x", "trunc.1 a",
    "trunc.N add zext.T an zext.T bn", "trunc.N mul sext.T an zext.T bn", "trunc.N sub sext.T an k", "trunc.N xor zext.T an k", "trunc.N and a nmh", "trunc.N or a hn", "trunc.N or a k", "trunc.N and a k", "trunc.N sel x k K", "trunc.N add a b",
    "sitofp.F sext.I i", "sitofp.G sext.I i", "sitofp.F a", "uitofp.F a", "uitofp.G a", "uitofp.F u", "uitofp.F x", "sitofp.G x", "uitofp.F an", "uitofp.G aw", "sitofp.F lshr a 1",
    "@E a a", "@C a k", "@C a imin", "@C a imax", "@C a -1", "@C a 0", "@C u u2", "@C u k", "ult or a 1 2", "ugt or a 1 1", "ult or a k k+", "ugt or a k k", "ult lshr a n 1",
    "@C zext.T an zext.T bn", "@C sext.T an sext.T bn", "@C sext.T an zext.T bn", "slt zext.T an zext.T bn", "sle zext.T an zext.T bn", "ugt zext.T an zext.T bn",
    "@E add a b add a c", "@E add a b add c a", "@E add b a add a c", "@E add b a add c a", "@E xor a b xor c b", "@E xor a b xor a c", "@E add a b a", "@E add a b b", "@E b add a b", "@E a add a b", "@E add a k add b k",
    "@C zext.T x 0", "@C zext.T x 1", "@C zext.T x k", "@C sext.T x 0", "@C sext.T x -1", "@C sext.T x k", "@C zext.T an k", "@C sext.T an k", "@C zext.T an nm", "@C sext.T an 3", "@C zext.T an 3", "@C sext.T an -3",
    "@C add a k K", "@C add ashr a 2 3 K", "slt add ashr a 2 3 10", "sgt add ashr a 3 -2 5", "@C add lshr a 2 3 7", "ult add lshr a 1 k K", "ugt add lshr a 2 5 9",
    "@E sub a b 0", "@E sub k a K", "@E sub a b k", "@E xor a b 0", "@E xor a k K", "@E xor a b k", "@E and a p p", "@E and a 1 0", "@E and a 1 1", "@E and a k K",
    "@E shl a n k", "@E shl a n hi", "@E shl a n 0", "@E shl a n p", "@C lshr a n k", "@C lshr a n 0", "@C lshr a n 1", "ult lshr a n 3", "ugt lshr a n 2", "@E lshr a n rest", "ult lshr a n rest",
    "@E urem a e 0", "@E srem a e 0", "@E urem a p 0", "@E srem a pp 0", "@E srem a -e 0", "@E srem a np 0", "@E urem a 12 0", "@E urem a 7 0", "@E urem a 1 0", "@E srem a imin 0", "@E urem a e k",
    "@E neg a k", "@E neg a imin", "@E not a k", "@E popcnt a 0", "@E bswap a k", "@E or zext.T x zext.T y 0", "@E or zext.T an zext.T x 0", "@E or a b 0",
    "@C sel x k K k", "@C sel x k K K", "@C sel x k K 0", "@C sel x k k+ k", "@C sel x 3 5 9", "@C sel x k+ k- k",
    "sel x a a", "sel not x a b", "sel x sel x a b c", "sel x a sel x b c", "sel x k k+", "sel x k+ k", "sel x k K", "sel x 1 0", "sel x 0 1", "sel x -1 0", "sel x 0 -1", "sel x 8 0", "sel x 0 p", "sel x p 0", "sel x k k-", "sel x 12 4", "sel x 4 12", "sel x imin 0",
    "sel eq a b a b", "sel ne a b a b", "sel eq a b b a", "sel ne a b b a", "sel eq a 0 w clz a", "sel eq a 0 w ctz a", "sel ne a 0 ctz a w", "sel ne a 0 clz a w", "sel eq a 0 w popcnt a", "sel eq a 0 k ctz a",
    "sel @C a k a k-", "sel @C a k a k+", "sel @C a k k- a", "sel @C a k k+ a", "sel @C a k a k", "sel @C a k k a", "sel slt a 0 neg a a", "sel sgt a 0 a neg a", "sel sgt a -1 a neg a", "sel slt a 1 neg a a", "sel sge a 0 a neg a", "sel sle a 0 neg a a", "sel @C a 0 neg a a", "sel @C a 0 a neg a", "sel slt a k neg a a",
    "sel @C an k zext.T an k", "sel @C an k k zext.T an", "sel @C an k zext.T an k-", "sel @C an k k+ zext.T an", "sel @C an bn zext.T an zext.T bn",
    "sel @C a b 1 0", "sel ult a b a b", "add sel x a 0 b", "sel x add a b a",
];

const TRUTH: &[&str] = &[
    "and @C a b @C a b", "or @C a b @C a b", "and @C a b @C b a", "or @C a b @C b a", "xor @C a b @C a b", "and sgt a b sge a b", "or ult a b ugt a b", "and ule a b uge a b", "and ule a b ne a b", "or sgt a b eq a b", "or ugt a b eq a b", "or ugt a b uge b a", "and sge a b ne a b", "and sge a b ne b a",
    "and sle a b ne a b", "and uge a b ne a b", "or slt a b sgt a b", "or slt a b sge a b", "and @C a b @C c b",
    "and @C a k @C a K", "or @C a k @C a K", "and @C a k @C a k+", "or @C a k @C a k+", "and @C a k @C b K", "or eq a k eq a k+", "and ne a k ne a k-", "and ugt a k ult a K", "or ult a k ugt a K", "and sge a k sle a K", "or slt a k sgt a K", "and uge a k ule a K", "or @C a imin @C a imax",
    "and sge a 0 slt a u", "and sgt a -1 sgt u a", "and sge a 0 sle a u", "and slt a u sge a 0", "and sge a 0 sge u a", "or slt a 0 sge a u", "or slt a 0 sgt a u", "or sgt a u slt a 0", "or slt a 0 sle u a", "and sge a 0 slt a b", "and sgt a -1 sle a u",
    "not @C a b", "not and @C a b @C b c", "not or @C a b @C a k", "not and x not y", "not or not x not y", "not and x y", "not oeq.B f g", "not une.B f g", "not ord.B f g", "not uno.B f g", "not olt.B f g", "not not x",
    "@E x y", "@C x y", "@C x 1", "@E x not x", "eq x not y", "xor x y", "xor not x y", "and x not x", "or x not x", "and x or x y", "or x and x y", "and x y", "andnot x y", "xor x 1",
    "sel x 1 y", "sel x y 0", "sel x 0 y", "sel x y 1", "sel x y x", "sel x x y", "sel x y z", "sel x y y", "sel not x y z", "sel @C a b x y", "sel x @C a b @C a b", "sel x 1 0", "sel x 0 1",
    "add x y", "sub x y", "mul x y", "neg x", "add x 1", "shl x y", "umin x y", "smax x y",
];

const FLOAT: &[&str] = &[
    "fmul f 1f", "fdiv f 1f", "fadd f -0f", "fadd f 0f", "fsub f 0f", "fsub f -0f", "fdiv f 2f", "fdiv f -4f", "fdiv f 3f", "fdiv f half", "fdiv f tiny", "fdiv f inf", "fcopysign f 2f", "fcopysign f -2f", "fcopysign f kf", "fmul f -1f", "fmul f 0f", "fdiv 1f f",
    "fadd f f", "fsub f f", "fadd f fneg g", "fsub f fneg g", "fneg fneg f", "fabs fneg f", "fabs fabs f", "fneg fsub f g", "fmin f f", "fmax f g", "fneg fabs f", "fsqrt fabs f", "@N kf",
    "sel olt.B f g f g", "sel olt.B f g g f", "sel ogt.B f g f g", "sel ogt.B f g g f", "sel @F f g f g", "sel @F f g g f", "sel ole.B f g f g", "sel x f g", "sel x sel x f g h", "sel @F f 0f f fneg f",
    "fptrunc.G fpext.F gg", "fpext.F fptrunc.G ff", "fptosi.T fpext.F gg", "fptoui.T kf", "fptosi.T kf",
    "smax smin fptosi.T f 100 0", "smin smax fptosi.T f 3 100", "smax smin fptosi.T f 7 9", "smax smin fptosi.T f 100 -3", "sel slt fptosi.T f 0 0 smin fptosi.T f 100", "sel sgt fptosi.T f 9 9 smax fptosi.T f 1", "sel slt fptosi.T f 0 0 smin fptosi.T f -2",
    "fptosi.T fmin fmax f 0f kf", "fptoui.T fmin fmax f 0f kf", "fptosi.T fmax fmin f kf kg", "fptoui.T fmax fmin f kf kg", "fptosi.T fmin f kf", "fptoui.T fmin f kf", "fptosi.T fmin kf f", "fptosi.T fmax f kf", "fptoui.T fmax f 0f",
    "fptoui.T fmul fmin fmax f 0f 1f kf", "fptosi.T fadd fmul fmin fmax f -1f 1f kf half", "fptosi.T sel x fmin f kf kg", "fptosi.T fneg fmin fmax f kf kg", "fptosi.T fabs fmin fmax f kf kg", "fptoui.T ffloor fmin fmax f 0f kf",
    "@F f f", "@F f g", "@F f kf", "@F kf kg", "@F f 0f",
];

struct Ctx {
    ty: Type,
    narrow: Type,
    wide: Type,
    float: Type,
    known: Vec<(&'static str, Value)>,
    k: [u64; 2],
    n: [u64; 2],
    e: [u64; 2],
    word: &'static str,
    group: Option<(&'static str, &'static str)>,
    steady: u32,
    odd: bool,
}

enum Item {
    Val(Value),
    Bits(u64),
}

const GROUPS: &[(&str, &[&str])] = &[
    ("@A", &["add", "mul", "and", "or", "xor", "smin", "smax", "umin", "umax"]),
    ("@S", &["shl", "lshr", "ashr", "rotl", "rotr"]),
    ("@M", &["smin", "smax", "umin", "umax"]),
    ("@Q", &["saddsat", "ssubsat", "uaddsat", "usubsat"]),
    ("@E", &["eq", "ne"]),
    ("@C", &["eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"]),
    ("@F", &["oeq.B", "une.B", "olt.B", "ole.B", "ogt.B", "oge.B", "ord.B", "uno.B"]),
    ("@N", &["fneg", "fabs", "fsqrt", "ffloor", "fceil", "ftrunc", "fround"]),
];

impl Gen<'_> {
    pub(super) fn idiom(&mut self) {
        let mut table = [40, 60, 30, if self.c.floats { 14 } else { 0 }, if self.c.vectors { 14 } else { 0 }, if self.c.memory { 24 } else { 0 }, 3];
        if self.c.vectors {
            table[0] += 10;
        }
        match self.r.weighted(&table) {
            0 => {
                let vector = self.c.vectors && self.r.chance(25);
                self.pattern(ANY, vector)
            }
            1 => self.pattern(SCALAR, false),
            2 => self.pattern(TRUTH, false),
            3 => self.pattern(FLOAT, false),
            4 => self.lanes_idiom(),
            5 => self.pointer_idiom(),
            _ => self.constant_idiom(),
        }
    }

    fn pattern(&mut self, table: &[&'static str], vector: bool) {
        let at = self.r.below(table.len());
        let ty = if vector { self.int_vector() } else { self.int_ty() };
        let bits = ty.scalar_bits();
        let by_size = |b: u32| [Type::I8, Type::I16, Type::I32, Type::I64][b.trailing_zeros() as usize - 3];
        let narrow = if bits == 8 { Type::B1 } else { by_size(8 << self.r.below(bits.trailing_zeros() as usize - 3)) };
        let wide = by_size((bits * 2).min(64));
        let n = [0; 2].map(|_: u64| self.r.range(1, bits as usize - 1) as u64);
        let k = [0; 2].map(|_: u64| if self.r.chance(50) { self.r.below(24) as u64 } else { self.r.int(bits) });
        let e = [0; 2].map(|_: u64| {
            let e = self.r.pick(&[3, 5, 6, 7, 9, 10, 11, 12, 14, 25, 28, 60, 100, 125, 641, 1000, 10007, 1000000007, 0, 0, 0]);
            let e = if e == 0 { self.r.int(bits) } else { e } & crate::sem::mask(bits) >> 1;
            if e < 2 { 7 } else { e }
        });
        let float = if self.r.chance(60) { Type::F64 } else { Type::F32 };
        let mut c = Ctx { ty, narrow, wide, float, known: vec![], k, n, e, word: "", group: None, steady: 0, odd: self.r.chance(25) };
        if (table[at].contains(".W") || table[at].contains("aw")) && wide == ty || table[at].contains(".N") && narrow == Type::B1 {
            return;
        }
        let mut words = table[at].split(' ');
        let v = self.expr(&mut c, &mut words);
        let ty = c.ty;
        let v = self.settle(v, ty);
        self.vals.push((self.f.ty(v), v));
    }
    fn int_vector(&mut self) -> Type {
        loop {
            let t = self.vec_ty();
            if !t.is_float() {
                return t;
            }
        }
    }

    fn settle(&mut self, x: Item, ty: Type) -> Value {
        match x {
            Item::Val(v) => v,
            Item::Bits(b) if ty.is_float() => self.b().ins(Inst::Fconst(ty, b)),
            Item::Bits(b) if ty == Type::B1 => self.iconst(ty, b as i64 & 1),
            Item::Bits(b) => self.mask_const(ty, crate::sem::sx(b, ty.scalar_bits()) as u64),
        }
    }
    fn pair(&mut self, a: Item, b: Item, or: Type) -> (Value, Value) {
        let ty = match (&a, &b) {
            (Item::Val(v), _) | (_, Item::Val(v)) => self.f.ty(*v),
            _ => or,
        };
        (self.settle(a, ty), self.settle(b, ty))
    }

    fn expr(&mut self, c: &mut Ctx, words: &mut dyn Iterator<Item = &'static str>) -> Item {
        let mut word = words.next().unwrap();
        if word.starts_with('@') {
            let same = matches!(word, "@A" | "@E" | "@Q") || self.r.chance(30);
            word = match c.group {
                Some((g, w)) if g == word && same => w,
                _ => {
                    let w = self.r.pick(GROUPS.iter().find(|g| g.0 == word).unwrap().1);
                    c.group = Some((word, w));
                    w
                }
            };
        }
        c.word = word;
        let (name, to) = word.split_once('.').unwrap_or((word, ""));
        if let Some(o) = BinOp::from_name(name) {
            let a = self.expr(c, words);
            c.steady += o.is_div() as u32;
            let b = self.expr(c, words);
            c.steady -= o.is_div() as u32;
            let (mut a, mut b) = self.pair(a, b, if o.is_float() { c.float } else { c.ty });
            if o.commutative() && self.r.chance(30) {
                std::mem::swap(&mut a, &mut b);
            }
            return self.made(c, Inst::Bin(o, a, b));
        }
        if let Some(cc) = Cc::from_name(name) {
            let (a, b) = (self.expr(c, words), self.expr(c, words));
            let (a, b) = self.pair(a, b, c.ty);
            let (cc, a, b) = if self.r.chance(15) { (cc.swap(), b, a) } else { (cc, a, b) };
            return self.made(c, Inst::Cmp(cc, a, b));
        }
        if let (Some(cc), "B") = (Fcc::from_name(name), to) {
            let (a, b) = (self.expr(c, words), self.expr(c, words));
            let (a, b) = self.pair(a, b, c.float);
            return self.made(c, Inst::Fcmp(cc, a, b));
        }
        if let (Some(o), "") = (UnOp::from_name(name), to) {
            let a = self.expr(c, words);
            let a = self.settle(a, if name.starts_with('f') { c.float } else { c.ty });
            return self.made(c, Inst::Un(o, a));
        }
        if let (Some(o), false) = (CastOp::from_name(name), to.is_empty()) {
            let a = self.expr(c, words);
            let a = self.settle(a, if matches!(o, CastOp::FpToSi | CastOp::FpToUi) { c.float } else { c.ty });
            let to = match to {
                "T" => c.ty,
                "N" => c.narrow,
                "W" => c.wide,
                "I" => Type::I64,
                "F" => Type::F64,
                "G" => Type::F32,
                _ => Type::B1,
            };
            return self.made(c, Inst::Cast(o, to, a));
        }
        if name == "sel" {
            c.steady += 1;
            let m = self.expr(c, words);
            c.steady -= 1;
            let m = self.settle(m, Type::B1);
            let (a, b) = (self.expr(c, words), self.expr(c, words));
            let or = if self.f.ty(m) == Type::B1 { c.ty } else { self.f.ty(m) };
            let (a, b) = self.pair(a, b, or);
            return self.made(c, Inst::Select(m, a, b));
        }
        self.leaf(c, name)
    }
    fn made(&mut self, c: &Ctx, op: Inst) -> Item {
        let v = self.raw(op);
        if self.r.chance(6) {
            self.vals.push((self.f.ty(v), v));
        }
        let ty = self.f.ty(v);
        if c.odd && c.steady == 0 && self.r.chance(12) && ty.is_int() && ty != Type::B1 {
            let o = self.r.pick(&[BinOp::Add, BinOp::Xor, BinOp::And, BinOp::Or, BinOp::Shl, BinOp::LShr]);
            let k = self.constant(ty);
            return Item::Val(self.raw(Inst::Bin(o, v, k)));
        }
        Item::Val(v)
    }

    fn leaf(&mut self, c: &mut Ctx, name: &'static str) -> Item {
        let bits = c.ty.scalar_bits();
        let m = crate::sem::mask(bits);
        let top = m ^ m >> 1;
        let nm = crate::sem::mask(c.narrow.scalar_bits());
        let (k, n) = (if c.odd && self.r.chance(15) { c.k[0].wrapping_add(1) } else { c.k[0] }, c.n[0]);
        let single = c.float == Type::F32;
        let fl = |v: f64| Item::Bits(if single { (v as f32).to_bits() as u64 } else { v.to_bits() });
        Item::Bits(match name {
            "k" => k,
            "K" => c.k[1],
            "k+" => k.wrapping_add(1) & m,
            "k-" => k.wrapping_sub(1) & m,
            "n" => n,
            "n2" => c.n[1],
            "n'" => bits as u64 - n,
            "w" => bits as u64,
            "wn" => bits as u64 + n,
            "wm" => bits as u64 * 2 - 1 & m,
            "wz" => bits as u64 * self.r.pick(&[1, 1, 2]) & m,
            "sx" => (bits - c.narrow.scalar_bits()) as u64,
            "p" => 1 << n,
            "pp" => 1 << (n - 1),
            "np" => (1u64 << (n - 1)).max(2).wrapping_neg() & m,
            "low" => (1 << n) - 1,
            "hi" => m << n & m,
            "rest" => m >> n,
            "nm" => nm,
            "nmh" => nm | k,
            "hn" => c.k[1] & !nm & m,
            "imin" => top,
            "imax" => m >> 1,
            "e" => c.e[0],
            "e2" => c.e[1],
            "-e" => c.e[0].wrapping_neg() & m,
            "hie" => c.e[0] | top,
            "0f" => return fl(0.0),
            "-0f" => return fl(-0.0),
            "1f" => return fl(1.0),
            "-1f" => return fl(-1.0),
            "2f" => return fl(2.0),
            "-2f" => return fl(-2.0),
            "3f" => return fl(3.0),
            "-4f" => return fl(-4.0),
            "half" => return fl(0.5),
            "inf" => return fl(f64::INFINITY),
            "tiny" => if single { 1 << 22 } else { 1 << 51 },
            "kf" | "kg" => self.r.float_bits(single),
            _ => match name.parse::<i64>() {
                Ok(v) => v as u64 & m,
                Err(_) => return Item::Val(self.variable(c, name)),
            },
        })
    }
    fn variable(&mut self, c: &mut Ctx, name: &'static str) -> Value {
        if let Some(v) = c.known.iter().find(|x| x.0 == name) {
            return v.1;
        }
        let half = crate::sem::mask(c.ty.scalar_bits()) >> 1;
        let v = match name {
            "a" | "b" | "c" => self.val(c.ty),
            "an" | "bn" => self.val(c.narrow),
            "aw" => self.val(c.wide),
            "x" | "y" | "z" => self.val(Type::B1),
            "i" => self.val(Type::I32),
            "f" | "g" | "h" => self.val(c.float),
            "ff" => self.val(Type::F64),
            "gg" => self.val(Type::F32),
            "u" | "u2" => {
                let (v, one) = (self.val(c.ty), self.mask_const(c.ty, 1));
                self.raw(Inst::Bin(BinOp::LShr, v, one))
            }
            "s" => {
                let (v, one) = (self.val(c.ty), self.mask_const(c.ty, 1));
                self.raw(Inst::Bin(BinOp::AShr, v, one))
            }
            "d" | "a'" => {
                let (v, one, half) = (self.val(c.ty), self.mask_const(c.ty, 1), self.mask_const(c.ty, half));
                let v = self.raw(Inst::Bin(BinOp::And, v, half));
                self.raw(Inst::Bin(BinOp::Or, v, one))
            }
            _ => panic!("unknown word `{name}`"),
        };
        c.known.push((name, v));
        v
    }

    fn lanes_idiom(&mut self) {
        let ty = self.vec_ty();
        let (s, n) = (ty.scalar(), ty.lanes() as usize);
        let (a, b) = (self.val(ty), self.val(ty));
        let (l, k) = (self.r.below(n) as u8, self.r.below(n) as u8);
        match self.r.below(18) {
            0 => {
                let x = self.raw(Inst::Extract(a, l));
                self.ins(Inst::Insert(a, x, l));
            }
            1 => {
                let x = self.val(s);
                let v = self.raw(Inst::Insert(a, x, l));
                let l = if self.r.chance(60) { l } else { k };
                self.ins(Inst::Extract(v, l));
            }
            2 => {
                let x = self.val(s);
                let v = self.raw(Inst::Splat(ty, x));
                self.ins(Inst::Extract(v, l));
            }
            3 | 4 => {
                let from = if self.r.chance(50) { 0 } else { n };
                let c = self.f.consts.push((from..from + n).map(|i| i as u8).collect());
                self.ins(Inst::Shuffle(a, b, c));
            }
            5 => {
                let idx = (0..n).map(|_| self.r.below(2 * n) as u8).collect();
                let c = self.f.consts.push(idx);
                let v = self.raw(Inst::Shuffle(a, b, c));
                self.ins(Inst::Extract(v, l));
            }
            6 => {
                let x = self.val(s);
                let v = self.raw(Inst::Splat(ty, x));
                let limit = if self.r.chance(70) { n } else { 2 * n };
                let idx = (0..n).map(|_| self.r.below(limit) as u8).collect();
                let c = self.f.consts.push(idx);
                let b = if self.r.chance(30) { v } else { b };
                self.ins(Inst::Shuffle(v, b, c));
            }
            7 | 8 => {
                let op = if s.is_float() { self.r.pick(&[RedOp::FAdd, RedOp::FMin, RedOp::FMax]) } else { self.r.pick(&RedOp::ALL[..9]) };
                let v = if self.r.chance(50) {
                    let x = self.val(s);
                    self.raw(Inst::Splat(ty, x))
                } else {
                    self.constant(ty)
                };
                self.ins(Inst::Reduce(op, v));
            }
            9 => {
                let v = self.constant(ty);
                let v = self.canon(v);
                self.ins(Inst::Un(UnOp::MoveMask, v));
            }
            10 => {
                let t = if s.is_float() { Type::int_of_bytes(s.scalar_bytes()).vec(ty.lanes()) } else { ty };
                let bits = self.r.pick(&[0, u64::MAX]);
                let m = self.lanes_const(t, |_| bits);
                self.ins(Inst::Select(m, a, b));
            }
            11 | 12 => self.narrowed_lanes(),
            13 | 14 => self.bytes_from_everywhere(),
            15 => self.places_in_a_block(),
            16 => self.tables_in_blocks(),
            _ => {
                let (x, y) = (self.constant(ty), self.constant(ty));
                let idx = (0..n).map(|_| self.r.below(2 * n) as u8).collect();
                let c = self.f.consts.push(idx);
                self.ins(Inst::Shuffle(x, y, c));
            }
        }
    }

    fn bytes_from_everywhere(&mut self) {
        let t = Type::I8.vec(self.r.pick(&[16, 32, 32]));
        let n = t.lanes() as usize;
        let (a, b) = (self.val(t), self.val(t));
        let turn = self.f.consts.push((0..n).map(|i| ((i + n / 2) % n) as u8).collect());
        let both = self.f.consts.push((0..n).map(|i| (i + n / 2) as u8).collect());
        let mut turned = |a: Value, b: Value| if self.r.chance(30) { self.raw(Inst::Shuffle(a, b, both)) } else { self.raw(Inst::Shuffle(a, a, turn)) };
        let sources = [a, turned(a, b), b, turned(b, a)];
        let (k, by, e) = (self.r.below(6), self.r.below(n + 1), self.r.pick(&[1, 2, 4, 8]));
        let (count, inside) = (n / e, |i: usize| i % e);
        let place = |r: &mut Rng, i: usize| match k {
            0 => i + by,
            1 => 2 * (i / e) * e + inside(i),
            2 => (2 * (i / e) + 1) * e + inside(i),
            3 => (i / e / 2 + i / e % 2 * count + by % 2 * count / 2) * e + inside(i),
            4 => (count - 1 - i / e) * e + inside(i),
            _ => r.below(2 * n),
        } % (2 * n);
        let mut masks = [(); 4].map(|_| vec![128u8; n]);
        for i in 0..n {
            let at = place(&mut self.r, i);
            let away = n == 32 && at % n / 16 != i / 16;
            masks[at / n * 2 + away as usize][i] = (at % 16) as u8;
            if self.r.chance(1) {
                masks[self.r.below(4)][i] = self.r.below(256) as u8;
            }
        }
        let empty = self.r.chance(20);
        let mut parts: Vec<Value> = vec![];
        for (mask, from) in masks.into_iter().zip(sources) {
            if empty || mask.iter().any(|x| *x < 128) {
                let c = self.f.consts.push(mask.into());
                let mask = self.raw(Inst::Vconst(t, c));
                parts.push(self.raw(Inst::ShuffleBytes(from, mask)));
            }
        }
        while parts.len() > 1 {
            let x = parts.swap_remove(self.r.below(parts.len()));
            let k = self.r.below(parts.len());
            parts[k] = if self.r.chance(50) { self.raw(Inst::Bin(BinOp::Or, x, parts[k])) } else { self.raw(Inst::Bin(BinOp::Or, parts[k], x)) };
        }
        if let Some(v) = parts.pop() {
            let x = self.val(t);
            self.ins(Inst::Bin(BinOp::Xor, v, x));
        }
    }

    fn tables_in_blocks(&mut self) {
        let sizes: Vec<u32> = [16, 32, 32, 64, 64].into_iter().filter(|w| *w <= self.widest()).collect();
        let w = self.r.pick(&sizes);
        let t = Type::I8.vec(w);
        let sides = if w == 16 { 2 } else { 1 + self.r.below(2) as u32 };
        let sources = [self.val(t), self.val(t)];
        let size = self.r.pick(&[1u32, 1, 1, 2, 4, 4, 8]);
        let all = sides * w;
        let at = if size == 1 {
            let x = self.val(t);
            let (op, k) = self.r.pick(&[(BinOp::And, all as u64 - 1), (BinOp::And, all as u64 * 2 - 1), (BinOp::UMin, all as u64), (BinOp::UMin, all as u64 - 1), (BinOp::LShr, 2), (BinOp::LShr, 1), (BinOp::Or, 0)]);
            let k = self.lanes_const(t, |_| k);
            self.raw(Inst::Bin(op, x, k))
        } else {
            let lanes = Type::I8.vec(w / size);
            let x = if lanes.bytes() >= 16 {
                self.val(lanes)
            } else {
                let (x, c) = (self.val(Type::I8.vec(16)), self.f.consts.push((0..lanes.lanes() as u8).collect()));
                self.raw(Inst::Shuffle(x, x, c))
            };
            let (op, k) = self.r.pick(&[(BinOp::UMin, (all / size) as u64), (BinOp::UMin, (all / size) as u64), (BinOp::And, (all / size) as u64 - 1), (BinOp::And, 255)]);
            let k = self.lanes_const(lanes, |_| k);
            let x = self.raw(Inst::Bin(op, x, k));
            let wrong = self.r.chance(4).then(|| self.r.below(w as usize));
            let c = self.f.consts.push((0..w).map(|k| if wrong == Some(k as usize) { 0 } else { (k / size) as u8 }).collect());
            let each = self.raw(Inst::Shuffle(x, x, c));
            let by = self.lanes_const(t, |_| size.trailing_zeros() as u64);
            let first = self.raw(Inst::Bin(BinOp::Shl, each, by));
            let bytes = (0..w).map(|k| if wrong == Some((k ^ 1) as usize) { 9 } else { (k % size) as u8 }).collect();
            let inside = self.f.consts.push(bytes);
            let inside = self.raw(Inst::Vconst(t, inside));
            self.raw(Inst::Bin(BinOp::Add, first, inside))
        };
        let mut parts = vec![];
        for k in 0..all / 16 {
            let source = sources[(k * 16 / w) as usize ^ self.r.chance(3) as usize];
            let block = if self.r.chance(3) { self.r.below(w as usize / 16) as u32 } else { k % (w / 16) } * 16;
            let table = if w == 16 {
                source
            } else {
                let c = self.f.consts.push((0..w).map(|i| (block + i % 16) as u8).collect());
                self.raw(Inst::Shuffle(source, source, c))
            };
            let before = if self.r.chance(3) { self.r.below(256) as u64 } else { (k as u64 * 16).wrapping_neg() & 255 };
            let before = self.lanes_const(t, |_| before);
            let past = if self.r.chance(3) { self.r.pick(&[0x60, 0x71, 0]) } else { 0x70 };
            let past = self.lanes_const(t, |_| past);
            let at = if k == 0 { at } else { self.raw(Inst::Bin(BinOp::Add, at, before)) };
            let at = self.raw(Inst::Bin(BinOp::UAddSat, at, past));
            parts.push(self.raw(Inst::ShuffleBytes(table, at)));
        }
        while parts.len() > 1 {
            let x = parts.swap_remove(self.r.below(parts.len()));
            let k = self.r.below(parts.len());
            parts[k] = self.raw(Inst::Bin(BinOp::Or, x, parts[k]));
        }
        let x = self.val(t);
        self.ins(Inst::Bin(BinOp::Xor, parts[0], x));
    }

    fn places_in_a_block(&mut self) {
        let t = Type::I8.vec(self.r.pick(&[16, 32]));
        let (a, x) = (self.val(t), self.val(t));
        let (op, k) = self.r.pick(&[(BinOp::And, 15), (BinOp::And, 7), (BinOp::And, 31), (BinOp::UMin, 15), (BinOp::UMin, 16), (BinOp::LShr, 4), (BinOp::LShr, 3)]);
        let (k, past) = (self.lanes_const(t, |_| k), self.r.pick(&[0x70, 0x70, 0x70, 0x71, 0x60]));
        let past = self.lanes_const(t, |_| past);
        let at = self.raw(Inst::Bin(op, x, k));
        let at = self.raw(Inst::Bin(BinOp::UAddSat, at, past));
        self.ins(Inst::ShuffleBytes(a, at));
    }

    fn narrowed_lanes(&mut self) {
        let (to, from) = self.r.pick(&[(Type::I8, Type::I16), (Type::I8, Type::I16), (Type::I16, Type::I32), (Type::I32, Type::I64), (Type::I8, Type::I32)]);
        let lanes = self.r.pick(&[4, 8, 16, 32]);
        let (small, big) = (to.vec(lanes), from.vec(lanes));
        if big.bytes() > self.widest() || small.bytes() < 8 {
            return;
        }
        let (a, b) = (self.val(small), self.val(small));
        let widen = self.r.pick(&[CastOp::Zext, CastOp::Zext, CastOp::Zext, CastOp::Sext]);
        let (x, y) = (self.raw(Inst::Cast(widen, big, a)), self.raw(Inst::Cast(CastOp::Zext, big, b)));
        let top = (1u64 << to.scalar_bits()) - 1;
        let near = |g: &mut Self, k: u64| if g.r.chance(85) { k } else { k.wrapping_add(g.r.pick(&[1, u64::MAX])) };
        let wide = match self.r.below(5) {
            4 => {
                let by = from.scalar_bits() - to.scalar_bits() + self.r.below(3) as u32;
                let by = self.lanes_const(big, |_| by as u64);
                let small = |g: &mut Self| {
                    let v = g.val(big);
                    g.raw(Inst::Bin(BinOp::AShr, v, by))
                };
                let p = small(self);
                let q = if self.r.chance(50) { small(self) } else { self.val(big) };
                let op = self.r.pick(&[BinOp::And, BinOp::UMin, BinOp::SMin, BinOp::SMax, BinOp::Or, BinOp::Xor, BinOp::Add, BinOp::Sub]);
                let (p, q) = if self.r.chance(50) { (p, q) } else { (q, p) };
                self.raw(Inst::Bin(op, p, q))
            }
            0 => {
                let (one, by) = (near(self, 1), near(self, 1).max(1));
                let (one, by) = (self.lanes_const(big, |_| one), self.lanes_const(big, |_| by));
                let (p, q) = self.r.pick(&[(x, y), (x, one), (one, y)]);
                let last = if (p, q) == (x, y) { one } else if p == one { x } else { y };
                let sum = self.raw(Inst::Bin(BinOp::Add, p, q));
                let sum = if self.r.chance(50) { self.raw(Inst::Bin(BinOp::Add, sum, last)) } else { self.raw(Inst::Bin(BinOp::Add, last, sum)) };
                self.raw(Inst::Bin(BinOp::LShr, sum, by))
            }
            1 => {
                let v = if self.r.chance(60) { self.val(big) } else { self.raw(Inst::Bin(BinOp::Sub, x, y)) };
                let (low, high) = if self.r.chance(50) { (0, top) } else { ((top / 2).wrapping_neg().wrapping_sub(1), top / 2) };
                let (low, high) = (near(self, low), near(self, high));
                let (low, high) = (self.lanes_const(big, |_| low), self.lanes_const(big, |_| high));
                if self.r.chance(50) {
                    let v = self.raw(Inst::Bin(BinOp::SMax, v, low));
                    self.raw(Inst::Bin(BinOp::SMin, v, high))
                } else {
                    let v = self.raw(Inst::Bin(BinOp::SMin, v, high));
                    self.raw(Inst::Bin(BinOp::SMax, v, low))
                }
            }
            2 => {
                let by = self.r.pick(&[1, to.scalar_bits() as u64 - 1, to.scalar_bits() as u64]);
                let by = self.lanes_const(big, |_| by);
                let op = self.r.pick(&[BinOp::Mul, BinOp::Add, BinOp::Or]);
                let v = self.raw(Inst::Bin(op, x, y));
                self.raw(Inst::Bin(BinOp::LShr, v, by))
            }
            _ => {
                let v = self.val(big);
                let mask = self.r.pick(&[top, top >> 1, top << 1, top << 1 | 1]);
                let mask = self.lanes_const(big, |_| mask);
                let op = self.r.pick(&[BinOp::And, BinOp::UMin]);
                self.raw(Inst::Bin(op, v, mask))
            }
        };
        self.ins(Inst::Cast(CastOp::Trunc, small, wide));
    }

    fn pointer_idiom(&mut self) {
        let Some(r) = self.region(false, 24) else { return };
        let ty = self.r.pick(&[Type::I64, Type::I32, Type::I8]);
        if self.r.chance(12) {
            return self.joined_idiom(r);
        }
        let last = ((r.size - ty.bytes()) / ty.bytes()) as usize;
        let at = (self.r.below(last + 1) as u32 * ty.bytes()) as i64;
        let int = |g: &mut Self, p: Value| g.raw(Inst::Cast(CastOp::PtrToInt, Type::I64, p));
        let ptr = |g: &mut Self, v: Value| g.raw(Inst::Cast(CastOp::IntToPtr, Type::PTR, v));
        let step = |g: &mut Self, base: Value, index: Value, scale: u32, disp: i64| g.raw(Inst::Addr { base, index, scale, disp: disp as i32 });
        let k = self.iconst(Type::I64, at);
        let two = self.iconst(Type::I64, 1);
        let x = self.val(Type::I64);
        let small = self.raw(Inst::Bin(BinOp::And, x, two));
        let (flip, by) = (self.r.chance(50), self.r.pick(&[1, 4]));
        let (d0, d1) = (self.r.below(5) as i64, self.r.below(5) as i64);
        let (p, off) = match self.r.below(14) {
            0 => {
                let n = int(self, r.ptr);
                (ptr(self, n), at)
            }
            1 => {
                let n = int(self, r.ptr);
                let (n, k) = if flip { (n, k) } else { (k, n) };
                let n = self.raw(Inst::Bin(BinOp::Add, n, k));
                (ptr(self, n), 0)
            }
            2 => {
                let n = int(self, r.ptr);
                let m = self.raw(Inst::Bin(BinOp::Mul, small, two));
                let n = self.raw(Inst::Bin(BinOp::Add, n, m));
                (ptr(self, n), 0)
            }
            3 => {
                let (a, b) = (step(self, r.ptr, Value::NONE, 1, at), step(self, r.ptr, Value::NONE, 1, 0));
                let c = self.val(Type::B1);
                (self.raw(Inst::Select(c, a, b)), 0)
            }
            4 => {
                let Some(q) = self.region(false, 16) else { return };
                let c = self.val(Type::B1);
                let p = self.raw(Inst::Select(c, r.ptr, q.ptr));
                self.ins(Inst::Load(ty, p, d0 as i32, Mem::align(1)));
                return;
            }
            5 => {
                let q = step(self, r.ptr, Value::NONE, 1, if d0 == 0 { 0 } else { at });
                let cc = self.r.pick(&[Cc::Eq, Cc::Ne]);
                self.ins(if flip { Inst::Cmp(cc, q, r.ptr) } else { Inst::Cmp(cc, r.ptr, q) });
                return;
            }
            6 => {
                let n = int(self, r.ptr);
                let z = self.iconst(Type::I64, 0);
                let cc = self.r.pick(&[Cc::Eq, Cc::Ne]);
                self.ins(Inst::Cmp(cc, n, z));
                return;
            }
            7 => {
                let i = self.raw(Inst::Bin(BinOp::Add, small, two));
                (step(self, r.ptr, i, 1 << d0.min(2), 0), 0)
            }
            8 => {
                let four = self.iconst(Type::I64, 4);
                let i = self.raw(Inst::Bin(BinOp::Or, small, four));
                (step(self, r.ptr, i, 1, 0), 0)
            }
            9 => {
                let by = self.r.range(1, 2) as i64;
                let k = self.iconst(Type::I64, by);
                let op = self.r.pick(&[BinOp::Shl, BinOp::Mul]);
                let i = self.raw(Inst::Bin(op, small, k));
                (step(self, r.ptr, i, 2, 0), 0)
            }
            10 => {
                let q = step(self, r.ptr, small, by, d0);
                (step(self, q, Value::NONE, 1, d1), 0)
            }
            11 => {
                let q = step(self, r.ptr, Value::NONE, 1, d0);
                (step(self, q, small, by, d1), 0)
            }
            12 => (step(self, r.ptr, k, 1, 0), 0),
            _ => {
                if self.r.chance(50) {
                    return self.forwarding_idiom(r);
                }
                (step(self, r.ptr, Value::NONE, by, at), 0)
            }
        };
        let any = Mem::align(1);
        if r.writable && r.local && self.r.chance(35) {
            let v = self.val(ty);
            self.eff(Inst::Store(v, p, off as i32, any));
            self.wrote(r);
            self.ins(Inst::Load(ty, r.ptr, at as i32, any));
        } else {
            self.ins(Inst::Load(ty, p, off as i32, any));
        }
    }

    fn joined_idiom(&mut self, r: Region) {
        let part = self.r.pick(&[Type::I8, Type::I8, Type::I8, Type::I16, Type::I32]);
        let whole = self.r.pick(&[Type::I16, Type::I32, Type::I32, Type::I64, Type::I64]);
        let (step, size) = (part.bytes(), whole.bytes());
        if step >= size || size + 1 > r.size {
            return;
        }
        let parts = size / step;
        let used = if self.r.chance(25) { (parts / 2).max(1) } else { parts };
        let at = self.r.below((r.size - size) as usize) as u32;
        let (backwards, defect) = (self.r.chance(50), if self.r.chance(30) { self.r.below(used as usize) as u32 } else { u32::MAX });
        let kind = self.r.below(4);
        let any = Mem::align(1);
        let mut total = Value::NONE;
        for k in 0..used {
            let bad = k == defect;
            let place = if backwards { (used - 1 - k) * step } else { k * step } + (bad && kind == 0) as u32;
            if bad && kind == 1 && r.writable {
                let v = self.val(Type::I8);
                let hit = at + self.r.below(size as usize) as u32;
                self.eff(Inst::Store(v, r.ptr, hit as i32, any));
                self.wrote(r);
            }
            let x = self.raw(Inst::Load(part, r.ptr, (at + place) as i32, any));
            let x = self.raw(Inst::Cast(if bad && kind == 2 { CastOp::Sext } else { CastOp::Zext }, whole, x));
            let by = (k * step * 8 + (bad && kind == 3) as u32) as i64;
            let by = self.iconst(whole, by);
            let x = if k == 0 && self.r.chance(70) { x } else { self.raw(Inst::Bin(BinOp::Shl, x, by)) };
            total = if total.is_none() {
                x
            } else {
                let op = self.r.pick(&[BinOp::Or, BinOp::Or, BinOp::Or, BinOp::Xor, BinOp::Add]);
                self.raw(Inst::Bin(op, total, x))
            };
            if self.r.chance(4) {
                self.vals.push((whole, total));
            }
        }
        self.vals.push((whole, total));
    }

    fn forwarding_idiom(&mut self, r: Region) {
        if !r.local {
            return;
        }
        let any = Mem::align(1);
        match self.r.below(4) {
            0 => {
                let slot = self.b().slot(8, 8);
                let p = self.raw(Inst::SlotAddr(slot, 0));
                let n = self.raw(Inst::Cast(CastOp::PtrToInt, Type::I64, r.ptr));
                let (first, second) = if self.r.chance(50) { (n, Type::PTR) } else { (r.ptr, Type::I64) };
                self.eff(Inst::Store(first, p, 0, any));
                let back = self.raw(Inst::Load(second, p, 0, any));
                if second == Type::PTR {
                    self.ins(Inst::Load(Type::I64, back, 0, any));
                } else {
                    self.ins(Inst::Cmp(Cc::Eq, back, n));
                }
            }
            1 => {
                let (a, b) = (self.data_ty(), self.data_ty());
                if a.bytes() > r.size || b.bytes() > r.size {
                    return;
                }
                let v = self.val(a);
                let v = self.canon(v);
                self.eff(Inst::Store(v, r.ptr, 0, any));
                let off = if b.bytes() < a.bytes() { self.r.below((a.bytes() - b.bytes()) as usize + 1) } else { 0 };
                let w = self.raw(Inst::Load(b, r.ptr, off as i32, any));
                let w = self.canon(w);
                self.vals.push((b, w));
            }
            2 => {
                let byte = if self.r.chance(50) { self.val(Type::I8) } else { self.constant(Type::I8) };
                let n = self.iconst(Type::I64, r.size as i64);
                self.eff(Inst::MemSet(r.ptr, byte, n, 0));
                let ty = self.data_ty();
                if ty.bytes() <= r.size {
                    let w = self.raw(Inst::Load(ty, r.ptr, 0, any));
                    let w = self.canon(w);
                    self.vals.push((ty, w));
                }
            }
            _ => {
                let v = self.val(Type::B1);
                self.eff(Inst::Store(v, r.ptr, 0, any));
                let ty = self.r.pick(&[Type::I8, Type::B1]);
                self.ins(Inst::Load(ty, r.ptr, 0, any));
            }
        }
    }

    fn constant_idiom(&mut self) {
        let inner = self.m.globals.push(Global { name: format!("c{}", self.m.globals.len()), data: (0..32).map(|i| i * 7 + 1).collect(), zeroed: 16, align_log2: 4, writable: false, relocs: vec![] });
        let mut data = vec![0u8; 40];
        data[16..24].copy_from_slice(&self.r.next().to_le_bytes());
        let add = self.r.below(24) as i64;
        let outer = self.m.globals.push(Global { name: format!("c{}", self.m.globals.len()), data, zeroed: 0, align_log2: 3, writable: false, relocs: vec![(8, Sym::Global(inner), add), (24, Sym::Global(inner), 0)] });
        let a = self.raw(Inst::GlobalAddr(outer, 0));
        let at = self.r.pick(&[8, 24]);
        let any = Mem::align(1);
        match self.r.below(4) {
            0 | 1 => {
                let p = self.raw(Inst::Load(Type::PTR, a, at, any));
                self.ins(Inst::Load(Type::I64, p, 0, any));
            }
            2 => {
                let p = self.raw(Inst::Load(Type::PTR, a, 0, any));
                let n = self.raw(Inst::Cast(CastOp::PtrToInt, Type::I64, p));
                let z = self.iconst(Type::I64, 0);
                self.ins(Inst::Cmp(Cc::Eq, n, z));
            }
            _ => {
                let n = self.raw(Inst::Load(Type::I64, a, at, any));
                let q = self.raw(Inst::Cast(CastOp::IntToPtr, Type::PTR, n));
                self.ins(Inst::Load(Type::I32, q, 4, any));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_pattern_builds_a_defined_program() {
        for table in [ANY, SCALAR, TRUTH, FLOAT] {
            for text in table {
                let words = text.split(' ').count();
                let mut need = 1usize;
                for w in text.split(' ') {
                    let name = w.split('.').next().unwrap();
                    let first = GROUPS.iter().find(|g| g.0 == name).map_or(name, |g| g.1[0].split('.').next().unwrap());
                    need -= 1;
                    need += if first == "sel" {
                        3
                    } else if BinOp::from_name(first).is_some() || Cc::from_name(first).is_some() || Fcc::from_name(first).is_some() {
                        2
                    } else {
                        (UnOp::from_name(first).is_some() || w.contains('.') && CastOp::from_name(first).is_some()) as usize
                    };
                }
                assert_eq!(need, 0, "`{text}` has {words} words");
            }
        }
    }
}
