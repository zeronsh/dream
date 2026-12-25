use super::rules;
use super::sat::{Lit, Origin, Origin2, Proof, neg, var};
use crate::rat::Rat;
use crate::term::{Arena, INF, Lin, NEG_INF, Op, Sort, T};
use dream_base::{FxHashMap, FxHashSet};

pub struct Checked {
    pub unfoldings: Vec<(T, T)>,
}

struct Follower {
    val: Vec<i8>,
    trail: Vec<Lit>,
}

impl Follower {
    fn value(&self, l: Lit) -> i8 {
        if l & 1 == 1 { -self.val[var(l)] } else { self.val[var(l)] }
    }
    fn assume(&mut self, l: Lit) {
        self.val[var(l)] = if l & 1 == 1 { -1 } else { 1 };
        self.trail.push(l);
    }
    fn follows(&mut self, clause: &[Lit], earlier: &[&[Lit]]) -> bool {
        let mut refuted = false;
        for &l in clause {
            match self.value(l) {
                0 => self.assume(neg(l)),
                1 => refuted = true,
                _ => {}
            }
        }
        for e in earlier {
            if refuted {
                break;
            }
            let mut left = e.iter().copied().filter(|l| self.value(*l) >= 0);
            match (left.next(), left.next()) {
                (None, _) => refuted = true,
                (Some(l), None) if self.value(l) == 0 => self.assume(l),
                _ => {}
            }
        }
        for l in self.trail.drain(..) {
            self.val[var(l)] = 0;
        }
        refuted
    }
}

pub fn check(ar: &mut Arena, inputs: &[T], p: &Proof) -> Result<Checked, String> {
    let index: FxHashMap<T, u32> = p.atoms.iter().enumerate().map(|(i, t)| (*t, i as u32)).collect();
    let inputs: FxHashSet<T> = inputs.iter().copied().collect();
    let mut follower = Follower { val: vec![0; p.atoms.len()], trail: vec![] };
    let mut definitions: FxHashMap<T, FxHashSet<Vec<Lit>>> = FxHashMap::default();
    let mut unfoldings = vec![];
    let lits_of = |ar: &mut Arena, c: &[T]| -> Option<Vec<Lit>> {
        let mut v = vec![];
        for &t in c {
            let (a, flip) = match ar.op(t) {
                Op::False => continue,
                Op::Not => (ar.arg(t, 0), 1),
                _ => (t, 0),
            };
            v.push(index.get(&a)? * 2 + flip);
        }
        v.sort();
        v.dedup();
        Some(v)
    };
    for (n, s) in p.steps.iter().enumerate() {
        let mut want = p.clause(s).to_vec();
        want.sort();
        want.dedup();
        let expect = |got: Option<Vec<Lit>>| if got.as_ref() == Some(&want) { Ok(()) } else { Err(format!("step {n}: {:?} gives {got:?}, not {want:?}", s.origin)) };
        match &s.origin {
            Origin::Input(t) => {
                if !inputs.contains(t) {
                    return Err(format!("step {n}: {t:?} is not an input"));
                }
                expect(lits_of(ar, &[*t]))?;
            }
            Origin::Definition(t) => {
                if !definitions.contains_key(t) {
                    let all = rules::definition(ar, *t);
                    definitions.insert(*t, all.iter().filter_map(|c| lits_of(ar, c)).collect());
                }
                if !definitions[t].contains(&want) {
                    return Err(format!("step {n}: not a definition of {t:?}"));
                }
            }
            Origin::Rule(r) => {
                let c = rules::clause(ar, *r);
                let got = lits_of(ar, &c);
                if got.as_ref() != Some(&want) {
                    let now: Vec<Option<bool>> = want.iter().map(|&l| by_range(ar, p.atoms[var(l)]).map(|b| b == (l & 1 == 0))).collect();
                    let left: Vec<Lit> = want.iter().zip(&now).filter(|x| x.1.is_none()).map(|x| *x.0).collect();
                    if !now.contains(&Some(true)) && got.as_ref() != Some(&left) {
                        expect(got)?;
                    }
                }
            }
            Origin::Instance(f, args) => {
                if ar.op(*f) != Op::Forall {
                    return Err(format!("step {n}: instance of a non-quantifier"));
                }
                if args.len() != ar.forall_shape(*f).1 as usize || !ar.bvar_kinds(*f).iter().zip(args).all(|(k, a)| ar.stands_for(*a, *k)) {
                    return Err(format!("step {n}: instance for a value of another kind"));
                }
                let body = ar.instantiate(*f, args);
                let nf = ar.not(*f);
                expect(lits_of(ar, &[nf, body]))?;
            }
            Origin::Unfold(t, f) => {
                unfoldings.push((*t, *f));
                expect(lits_of(ar, &[*f]))?;
            }
            Origin::Congruence => {
                if !congruence_refutes(ar, &p.atoms, &want) {
                    return Err(format!("step {n}: congruence does not imply {want:?}"));
                }
            }
            Origin::Arithmetic => {
                let items = p.items(s);
                if !farkas_refutes(ar, &p.atoms, &want, items) {
                    return Err(format!("step {n}: bad arithmetic certificate {items:?}"));
                }
            }
            Origin::Learned => {
                let earlier = p.earlier(s);
                if earlier.iter().any(|e| *e as usize >= n) {
                    return Err(format!("step {n}: follows from what comes later"));
                }
                let earlier: Vec<&[Lit]> = earlier.iter().map(|e| p.clause(&p.steps[*e as usize])).collect();
                if !follower.follows(&want, &earlier) {
                    return Err(format!("step {n}: learned clause {want:?} does not follow from {earlier:?}"));
                }
            }
        }
    }
    if !p.steps.iter().any(|s| p.clause(s).is_empty()) {
        return Err("the proof does not reach a contradiction".into());
    }
    Ok(Checked { unfoldings })
}

fn by_range(ar: &mut Arena, atom: T) -> Option<bool> {
    if ar.op(atom) != Op::Le {
        return None;
    }
    let args = ar.args(atom).to_vec();
    match ar.remake(atom, &args) {
        Arena::TRUE => Some(true),
        Arena::FALSE => Some(false),
        _ => None,
    }
}

fn farkas_refutes(ar: &Arena, atoms: &[T], clause: &[Lit], items: &[(Origin2, Rat)]) -> bool {
    let mut sum: FxHashMap<T, Rat> = FxHashMap::default();
    let mut konst = Rat::ZERO;
    for (o, r) in items {
        let (lin, any_sign) = match o {
            Origin2::Lit(l) => {
                if !clause.contains(&neg(*l)) {
                    return false;
                }
                let t = atoms[var(*l)];
                match (ar.op(t), l & 1 == 0) {
                    (Op::Le, true) => (Some(ar.lin(ar.arg(t, 0))), false),
                    (Op::Le, false) => (Lin::konst(1).add_scaled(-1, &ar.lin(ar.arg(t, 0))), false),
                    (Op::Eq, true) if ar.sort(ar.arg(t, 0)) == Sort::Int => (ar.lin(ar.arg(t, 0)).add_scaled(-1, &ar.lin(ar.arg(t, 1))), true),
                    _ => return false,
                }
            }
            Origin2::Low(t) => {
                let lo = ar.range(*t).0;
                if lo == NEG_INF {
                    return false;
                }
                (Lin::konst(lo).add_scaled(-1, &ar.lin(*t)), false)
            }
            Origin2::High(t) => {
                let hi = ar.range(*t).1;
                if hi == INF {
                    return false;
                }
                (ar.lin(*t).add_scaled(-1, &Lin::konst(hi)), false)
            }
        };
        let Some(lin) = lin else { return false };
        if !any_sign && r.n < 0 {
            return false;
        }
        let Ok(k) = Rat::whole(lin.k).and_then(|k| k.mul(*r)).and_then(|x| konst.add(x)) else { return false };
        konst = k;
        for (t, c) in lin.v {
            let e = sum.entry(t).or_insert(Rat::ZERO);
            match Rat::whole(c).and_then(|c| c.mul(*r)).and_then(|x| e.add(x)) {
                Ok(v) => *e = v,
                Err(_) => return false,
            }
        }
    }
    konst.n > 0 && sum.values().all(|v| v.is_zero())
}

fn congruence_refutes(ar: &Arena, atoms: &[T], clause: &[Lit]) -> bool {
    let mut terms = vec![Arena::TRUE, Arena::FALSE];
    let mut seen: FxHashSet<T> = terms.iter().copied().collect();
    let mut stack: Vec<T> = clause.iter().map(|&l| atoms[var(l)]).collect();
    while let Some(t) = stack.pop() {
        if seen.insert(t) {
            terms.push(t);
            stack.extend_from_slice(ar.args(t));
        }
    }
    terms.sort();
    let at: FxHashMap<T, usize> = terms.iter().enumerate().map(|(i, t)| (*t, i)).collect();
    let mut up: Vec<usize> = (0..terms.len()).collect();
    fn find(up: &mut [usize], mut x: usize) -> usize {
        while up[x] != x {
            up[x] = up[up[x]];
            x = up[x];
        }
        x
    }
    for &l in clause {
        let t = atoms[var(l)];
        let holds = l & 1 == 1;
        let (a, b) = (find(&mut up, at[&t]), find(&mut up, at[&Arena::boolean(holds)]));
        up[a] = b;
        if holds && ar.op(t) == Op::Eq {
            let (a, b) = (find(&mut up, at[&ar.arg(t, 0)]), find(&mut up, at[&ar.arg(t, 1)]));
            up[a] = b;
        }
    }
    let constant = |t: T| matches!(ar.op(t), Op::True | Op::False | Op::Str) || ar.as_int(t).is_some();
    loop {
        let mut konst: FxHashMap<usize, T> = FxHashMap::default();
        for (i, &t) in terms.iter().enumerate() {
            if constant(t) && *konst.entry(find(&mut up, i)).or_insert(t) != t {
                return true;
            }
        }
        let mut changed = false;
        let mut table: FxHashMap<(Op, u16, u64, Vec<i128>, Vec<usize>), usize> = FxHashMap::default();
        for (i, &t) in terms.iter().enumerate() {
            let nd = ar.node(t);
            if ar.args(t).is_empty() {
                continue;
            }
            let mut roots: Vec<usize> = ar.args(t).iter().map(|a| find(&mut up, at[a])).collect();
            let mut join = |up: &mut Vec<usize>, x: usize, y: usize| {
                let (x, y) = (find(up, x), find(up, y));
                if x != y {
                    up[x] = y;
                    changed = true;
                }
            };
            if nd.op == Op::Not
                && let Some(&k) = konst.get(&roots[0])
            {
                join(&mut up, i, at[&Arena::boolean(k == Arena::FALSE)]);
            }
            if nd.op == Op::Eq {
                if roots[0] == roots[1] {
                    join(&mut up, i, at[&Arena::TRUE]);
                } else if let (Some(a), Some(b)) = (konst.get(&roots[0]), konst.get(&roots[1]))
                    && a != b
                {
                    join(&mut up, i, at[&Arena::FALSE]);
                }
                roots.sort();
            }
            let (payload, coefs) = if nd.op == Op::Lin { (0, [&[ar.lin_const(t)], ar.lin_coefs(t)].concat()) } else { (nd.payload, vec![]) };
            let j = *table.entry((nd.op, nd.k.0, payload, coefs, roots)).or_insert(i);
            join(&mut up, i, j);
        }
        if !changed {
            return false;
        }
    }
}
