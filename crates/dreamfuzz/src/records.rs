use crate::dice::Dice;
use crate::grids::{ITEMS, Item, SPREAD};
use crate::helpers::Helper;
use crate::model::tree::{Mode, Ty};
use crate::model::value::Value;

const MEMBERS: [&str; 4] = ["a", "b", "c", "d"];
const MOST: u64 = 63;

#[derive(Clone)]
enum Term {
    Own(usize),
    Other(usize),
    Factor,
    Sum(usize),
    Small(u64),
    Two(Sign, Box<Term>, Box<Term>),
    Per(Box<Term>, u64),
    Less(Box<Term>, Box<Term>),
}
#[derive(Clone, Copy)]
enum Sign {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy, PartialEq)]
enum Lay {
    Struct,
    Array,
    Flat,
}

struct Kernel {
    item: &'static Item,
    lay: Lay,
    width: usize,
    at_once: bool,
    steps: Vec<(usize, Term)>,
    sums: Vec<Term>,
}

impl Kernel {
    fn drawn(d: &mut Dice) -> Kernel {
        let width = d.between(2, 4);
        let item = &ITEMS[d.below(ITEMS.len())];
        let summed = if d.chance(35) { width } else { 0 };
        let model = Term::drawn(d, width, summed, 2);
        let alike = d.chance(75);
        let mut each = |d: &mut Dice, k: usize| match () {
            _ if alike && d.chance(60) => model.turned(k, width),
            _ if alike => model.mixed(d, width, summed),
            _ => Term::drawn(d, width, summed, 2),
        };
        let mut steps: Vec<(usize, Term)> = (0..width).map(|k| (k, each(d, k))).collect();
        if d.chance(20) {
            steps.reverse();
        }
        if d.chance(15) {
            steps.pop();
        }
        let sums = (0..summed).map(|k| each(d, k)).collect();
        Kernel { item, lay: d.pick(&[Lay::Struct, Lay::Struct, Lay::Array, Lay::Flat]), width, at_once: d.chance(40), steps, sums }
    }
    fn place(&self, list: &str, k: usize) -> String {
        match self.lay {
            Lay::Struct => format!("{list}[i].{}", MEMBERS[k]),
            Lay::Array => format!("{list}[i][{k}]"),
            Lay::Flat => format!("{list}[i * {} + {k}]", self.width),
        }
    }
    fn text(&self, t: &Term) -> String {
        match t {
            Term::Own(k) => self.place("own", *k),
            Term::Other(k) => self.place("other", *k),
            Term::Factor => "factor".into(),
            Term::Sum(k) => format!("s{k}"),
            Term::Small(n) => format!("({n} as {})", self.item.ty),
            Term::Two(sign, a, b) => format!("({} {} {})", self.text(a), self.item.signs[*sign as usize], self.text(b)),
            Term::Per(a, n) => format!("({} / {n})", self.text(a)),
            Term::Less(a, b) => {
                let (a, b) = (self.text(a), self.text(b));
                format!("(if {a} < {b} {{ {a} }} else {{ {b} }})")
            }
        }
    }
    fn value(&self, t: &Term, own: &[u64], other: &[u64], factor: u64, sums: &[u64]) -> u64 {
        let of = |t: &Term| self.value(t, own, other, factor, sums);
        match t {
            Term::Own(k) => own[*k],
            Term::Other(k) => other[*k],
            Term::Factor => factor,
            Term::Sum(k) => sums[*k],
            Term::Small(n) => (self.item.small)(*n),
            Term::Two(Sign::Add, a, b) => (self.item.add)(of(a), of(b)),
            Term::Two(Sign::Sub, a, b) => (self.item.sub)(of(a), of(b)),
            Term::Two(Sign::Mul, a, b) => (self.item.mul)(of(a), of(b)),
            Term::Per(a, n) => (self.item.per)(of(a), *n),
            Term::Less(a, b) => {
                let (a, b) = (of(a), of(b));
                if (self.item.is_less)(a, b) { a } else { b }
            }
        }
    }
    fn body(&self, own: &str) -> String {
        let mut lines = vec![];
        if self.at_once {
            lines.extend(self.steps.iter().map(|(k, t)| format!("let n{k} = {}", self.text(t))));
            lines.extend(self.steps.iter().map(|(k, _)| format!("{} = n{k}", self.place(own, *k))));
        } else {
            lines.extend(self.steps.iter().map(|(k, t)| format!("{} = {}", self.place(own, *k), self.text(t))));
        }
        lines.extend(self.sums.iter().enumerate().map(|(k, t)| format!("s{k} = s{k} {} {}", self.item.signs[0], self.text(t))));
        lines.join("\n        ")
    }
    fn run(&self, own: &mut [u64], other: &[u64], factor: u64) -> Vec<u64> {
        let mut sums = vec![0; self.sums.len()];
        for (own, other) in own.chunks_exact_mut(self.width).zip(other.chunks_exact(self.width)) {
            let mut new = own.to_vec();
            for (k, t) in &self.steps {
                new[*k] = self.value(t, own, other, factor, &sums);
                if !self.at_once {
                    own[*k] = new[*k];
                }
            }
            own.copy_from_slice(&new);
            for (k, t) in self.sums.iter().enumerate() {
                sums[k] = (self.item.add)(sums[k], self.value(t, own, other, factor, &sums));
            }
        }
        sums
    }
}

impl Term {
    fn drawn(d: &mut Dice, width: usize, summed: usize, depth: usize) -> Term {
        if depth == 0 || d.chance(15) {
            return match d.below(9) {
                0..=2 => Term::Own(d.below(width)),
                3..=5 => Term::Other(d.below(width)),
                6 => Term::Factor,
                7 if summed > 0 => Term::Sum(d.below(summed)),
                _ => Term::Small(d.between(1, 7) as u64),
            };
        }
        if d.chance(15) {
            let a = Box::new(Term::drawn(d, width, summed, depth - 1));
            return if d.chance(50) { Term::Per(a, d.pick(&[2, 3, 7, 10, 16, 100])) } else { Term::Less(a, Box::new(Term::drawn(d, width, summed, depth - 1))) };
        }
        let sign = d.pick(&[Sign::Add, Sign::Add, Sign::Sub, Sign::Mul, Sign::Mul]);
        Term::Two(sign, Box::new(Term::drawn(d, width, summed, depth - 1)), Box::new(Term::drawn(d, width, summed, depth - 1)))
    }
    fn changed(&self, leaf: &mut dyn FnMut(&Term) -> Term) -> Term {
        match self {
            Term::Two(sign, a, b) => {
                let a = a.changed(leaf);
                Term::Two(*sign, Box::new(a), Box::new(b.changed(leaf)))
            }
            Term::Per(a, n) => Term::Per(Box::new(a.changed(leaf)), *n),
            Term::Less(a, b) => {
                let a = a.changed(leaf);
                Term::Less(Box::new(a), Box::new(b.changed(leaf)))
            }
            t => leaf(t),
        }
    }
    fn turned(&self, by: usize, width: usize) -> Term {
        self.changed(&mut |t| match t {
            Term::Own(k) => Term::Own((k + by) % width),
            Term::Other(k) => Term::Other((k + by) % width),
            t => t.clone(),
        })
    }
    fn mixed(&self, d: &mut Dice, width: usize, summed: usize) -> Term {
        self.changed(&mut |t| match t {
            Term::Own(_) => Term::Own(d.below(width)),
            Term::Other(_) => Term::Other(d.below(width)),
            Term::Sum(_) => Term::Sum(d.below(summed)),
            t => t.clone(),
        })
    }
}

pub fn helper(seed: u64) -> Helper {
    let mut d = Dice::new(seed ^ 0x7a31_44c9);
    let k = Kernel::drawn(&mut d);
    let (ty, width, name) = (k.item.ty, k.width, format!("records_{seed}"));
    let apart = if d.chance(70) { "@noinline\n" } else { "" };
    let record = format!("Rec{seed}");
    let members = &MEMBERS[..width];
    let (list, declared, made) = match k.lay {
        Lay::Struct => {
            let fields = members.iter().map(|m| format!("{m}: {ty}")).collect::<Vec<_>>().join(", ");
            let values = (0..width).map(|j| format!("{}: make_{name}(xs, start, i * {width} + {j})", members[j])).collect::<Vec<_>>().join(", ");
            (record.clone(), format!("struct {record} {{ {fields} }}\n\n"), format!("(0..n).iter().map(|i| {record} {{ {values} }})"))
        }
        Lay::Array => {
            let values = (0..width).map(|j| format!("make_{name}(xs, start, i * {width} + {j})")).collect::<Vec<_>>().join(", ");
            (format!("[{ty}; {width}]"), String::new(), format!("(0..n).iter().map(|i| [{values}])"))
        }
        Lay::Flat => (ty.to_owned(), String::new(), format!("(0..n * {width}).iter().map(|i| make_{name}(xs, start, i))")),
    };
    let several = if k.lay == Lay::Flat { "" } else { "for x in own { " };
    let digested = |x: &str| format!("h = h *% 31 +% digest_{name}({x})");
    let told = match k.lay {
        Lay::Struct => format!("{several}{} }}", members.iter().map(|m| digested(&format!("x.{m}"))).collect::<Vec<_>>().join("; ")),
        Lay::Array => format!("{several}{} }}", (0..width).map(|j| digested(&format!("x[{j}]"))).collect::<Vec<_>>().join("; ")),
        Lay::Flat => format!("for x in own {{ {} }}", digested("x")),
    };
    let sums = k.sums.len();
    let ret = if sums == 0 { String::new() } else { format!(" -> [{ty}; {sums}]") };
    let opened: String = (0..sums).map(|j| format!("    var s{j} = 0 as {ty}\n")).collect();
    let closed = if sums == 0 { String::new() } else { format!("\n    [{}]", (0..sums).map(|j| format!("s{j}")).collect::<Vec<_>>().join(", ")) };
    let (loop_head, inner) = match k.lay {
        Lay::Flat if d.chance(50) => (format!("for i in 0..min(own.len, other.len) / {width}"), k.body("own")),
        _ => ("for i in 0..n".to_owned(), k.body("own")),
    };
    let called = if sums == 0 { format!("on_{name}(mut own, other, n, factor)") } else { format!("for s in on_{name}(mut own, other, n, factor) {{ {} }}", digested("s")) };
    let nan = if ty.starts_with('f') { format!("if x.is_nan() {{ 0 }} else {{ {} }}", k.item.digest) } else { k.item.digest.to_owned() };
    let text = format!(
        "{declared}fn make_{name}(xs: [u64], start: u64, i: usize) -> {ty} {{\n    let x = if i < xs.len {{ xs[i] }} else {{ (start +% i as u64) *% 0x9e3779b97f4a7c15 >> 7 }}\n    {}\n}}\n\nfn digest_{name}(x: {ty}) -> u64 {{ {nan} }}\n\n\
         {apart}fn on_{name}(mut own: [{list}], other: [{list}], n: usize, factor: {ty}){ret} {{\n{opened}    {loop_head} {{\n        {inner}\n    }}{closed}\n}}\n\n\
         fn {name}(xs: [u64], count: u64, start: u64) -> u64\n    needs Alloc\n{{\n    let n = (count & {MOST}) as usize\n    \
         var own: Vec<{list}> = {made}.collect()\n    var h = 0u64\n    let factor = make_{name}(xs, start, 3)\n    {{\n        let start = start ^ 0x55\n        let other: Vec<{list}> = {made}.collect()\n        {called}\n    }}\n    {told}\n    h\n}}",
        k.item.make
    );
    Helper {
        text,
        name,
        params: || vec![(Mode::Read, Ty::Slice(Box::new(Ty::U64))), (Mode::Read, Ty::U64), (Mode::Read, Ty::U64)],
        ret: || Ty::U64,
        allocates: true,
        run: Box::new(move |v| {
            let given: Vec<u64> = v[0].items().iter().map(|x| x.int() as u64).collect();
            let (n, start) = ((v[1].int() as u64 & MOST) as usize, v[2].int() as u64);
            let made = |start: u64, i: usize| (k.item.made)(given.get(i).copied().unwrap_or(start.wrapping_add(i as u64).wrapping_mul(SPREAD) >> 7));
            let mut own: Vec<u64> = (0..n * k.width).map(|i| made(start, i)).collect();
            let other: Vec<u64> = (0..n * k.width).map(|i| made(start ^ 0x55, i)).collect();
            let sums = k.run(&mut own, &other, made(start, 3));
            let digest = sums.iter().chain(&own).fold(0u64, |s, x| s.wrapping_mul(31).wrapping_add(k.item.told(*x)));
            Ok(Value::Int(digest as i128))
        }),
    }
}
