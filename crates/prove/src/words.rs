use crate::visit::children;
use dream_base::{FxHashMap, List, Symbol, sym};
use dream_thir::*;

pub type Names = FxHashMap<LocalId, (String, u8)>;

pub struct Words<'a> {
    pub p: &'a Program,
    pub b: &'a Body,
    pub names: &'a Names,
}

const LOOSE: u8 = 0;
const IMPLIES: u8 = 1;
const OR: u8 = 2;
const AND: u8 = 3;
const COMPARE: u8 = 4;
const TERMS: u8 = 6;
pub const TIGHT: u8 = 9;
const LONG: usize = 160;

fn operator(op: BinOp, ov: Overflow) -> (String, u8) {
    let (s, p) = match op {
        BinOp::Add => ("+", TERMS),
        BinOp::Sub => ("-", TERMS),
        BinOp::Mul => ("*", 7),
        BinOp::Div => ("/", 7),
        BinOp::Rem => ("%", 7),
        BinOp::Shl => ("<<", 5),
        BinOp::Shr => (">>", 5),
        BinOp::And => ("&", 5),
        BinOp::Or => ("|", 5),
        BinOp::Xor => ("^", 5),
        BinOp::Eq => ("==", COMPARE),
        BinOp::Ne => ("!=", COMPARE),
        BinOp::Lt => ("<", COMPARE),
        BinOp::Le => ("<=", COMPARE),
        BinOp::Gt => (">", COMPARE),
        BinOp::Ge => (">=", COMPARE),
    };
    let how = match ov {
        _ if p == COMPARE => "",
        Overflow::Trap => "",
        Overflow::Wrap => "%",
        Overflow::Saturate => "|",
    };
    (format!("{s}{how}"), p)
}

impl Words<'_> {
    pub fn say(&self, e: ExprId) -> String {
        shorten(self.at(e, LOOSE))
    }
    pub fn whole(&self, e: ExprId) -> String {
        let mut said = self.at(e, LOOSE);
        let mut open = vec![e];
        while let Some(e) = open.pop() {
            let mut inside = vec![];
            children(self.b, e, &mut |x| inside.push(x));
            let kind = self.b.exprs[e].kind;
            if matches!(kind, ExprKind::Block { stmts, .. } if !stmts.is_empty()) || matches!(kind, ExprKind::If { els, .. } if els.is_none()) || self.expr(e).0 == "_" {
                let shown = format!("{kind:?}");
                let name = shown.split(|c: char| !c.is_alphanumeric()).next().unwrap_or("").to_lowercase();
                said += &format!("; {name}: {}", self.list(inside.iter().copied()));
            }
            open.extend(inside);
        }
        said
    }
    pub fn atom(&self, e: ExprId) -> String {
        self.at(e, TIGHT)
    }
    pub fn local(&self, l: LocalId) -> String {
        self.named(l).0
    }
    fn named(&self, l: LocalId) -> (String, u8) {
        self.names.get(&l).cloned().unwrap_or_else(|| match self.b.locals[l].name.as_str() {
            "" => ("_".into(), TIGHT),
            _ => (written(self.b.locals[l].name), TIGHT),
        })
    }
    fn list(&self, l: impl Iterator<Item = ExprId>) -> String {
        l.map(|e| self.at(e, LOOSE)).collect::<Vec<_>>().join(", ")
    }
    fn end(&self, e: ExprId) -> String {
        if e.is_some() { self.at(e, COMPARE) } else { String::new() }
    }
    fn at(&self, e: ExprId, around: u8) -> String {
        let (s, own) = self.expr(e);
        if own < around { format!("({s})") } else { s }
    }
    fn field(&self, t: Ty, variant: u32, i: u32) -> String {
        let named = t.erase_views().as_adt().and_then(|(d, _)| self.p.adts.get(&d)).and_then(|a| a.variants.get(variant as usize)?.fields.get(i as usize));
        named.map_or_else(|| i.to_string(), |f| f.name.to_string())
    }
    fn compared(&self, def: DefId) -> Option<&'static str> {
        let of = self.p.defs[def].parent;
        let of = self.p.impls.get(&of).map_or(of, |i| if let ImplOf::Trait(t) = i.of { t.def } else { of });
        if ![sym::EQ, sym::ORD].iter().any(|t| self.p.lang.items.get(t) == Some(&of)) {
            return None;
        }
        [("eq", "=="), ("ne", "!="), ("lt", "<"), ("le", "<="), ("gt", ">"), ("ge", ">=")].into_iter().find(|x| x.0 == self.p.defs[def].name.as_str()).map(|x| x.1)
    }
    pub fn equality(&self, e: ExprId) -> Option<(ExprId, ExprId)> {
        match self.b.exprs[e].kind {
            ExprKind::Binary(BinOp::Eq, _, l, r) => Some((l, r)),
            ExprKind::Call { callee: Callee::Fn { def, .. } | Callee::Trait { method: def, .. }, args, .. } if self.compared(def) == Some("==") => match self.b.args[args] {
                [l, r] => Some((l.value, r.value)),
                _ => None,
            },
            _ => None,
        }
    }
    fn item(&self, var: LocalId, body: ExprId) -> Option<(ExprId, Arm)> {
        let b = self.b;
        let ExprKind::Match { scrut, arms, .. } = b.exprs[body].kind else {
            return None;
        };
        let (ExprKind::Index(of, _), [item], true) = (b.exprs[scrut].kind, &b.arms[arms], b.locals[var].name.as_str().is_empty()) else {
            return None;
        };
        Some((of, *item))
    }
    pub fn expr(&self, e: ExprId) -> (String, u8) {
        let b = self.b;
        let x = b.exprs[e];
        let name = |d: DefId| written(self.p.defs[d].name);
        let tight = |s: String| (s, TIGHT);
        match x.kind {
            ExprKind::Int(i) => (i.to_string(), if i < 0 { 8 } else { TIGHT }),
            ExprKind::Float(f) => tight(format!("{:?}", f64::from_bits(f))),
            ExprKind::Bool(v) => tight(v.to_string()),
            ExprKind::Char(c) => tight(format!("{:?}", char::from_u32(c).unwrap_or('?'))),
            ExprKind::Str(s) => tight(format!("{:?}", s.as_str())),
            ExprKind::Bytes(s) => tight(format!("b{:?}", s.as_str())),
            ExprKind::Wide(s) => tight(format!("L{:?}", s.as_str())),
            ExprKind::Local(l) => self.named(l),
            ExprKind::Const(d, _) | ExprKind::FnItem(d, _) => tight(name(d)),
            ExprKind::ConstParam(t) => tight(self.p.ty_str(t)),
            ExprKind::Unary(op, _, a) => {
                let sign = match op {
                    UnOp::Neg => "-",
                    UnOp::Not => "!",
                    UnOp::BitNot => "~",
                };
                (format!("{sign}{}", self.at(a, 8)), 8)
            }
            ExprKind::Binary(op, ov, l, r) => {
                let (op, p) = operator(op, ov);
                (format!("{} {op} {}", self.at(l, p), self.at(r, p + 1)), p)
            }
            ExprKind::Logic(op, l, r) => {
                let (op, p) = match op {
                    LogicOp::And => ("&&", AND),
                    LogicOp::Or => ("||", OR),
                    LogicOp::Implies => ("implies", IMPLIES),
                };
                (format!("{} {op} {}", self.at(l, if p == IMPLIES { OR } else { p }), self.at(r, p)), p)
            }
            ExprKind::Cast(a) => (format!("{} as {}", self.at(a, 8), self.p.ty_str(x.ty)), 8),
            ExprKind::Coerce(_, a) | ExprKind::Comptime(a) => self.expr(a),
            ExprKind::Is(a, _, p) => (format!("{} is {}", self.at(a, 5), self.pat(p)), COMPARE),
            ExprKind::Field(a, i) => tight(format!("{}.{}", self.at(a, TIGHT), self.field(b.exprs[a].ty, 0, i))),
            ExprKind::Len(a) => tight(format!("{}.len", self.at(a, TIGHT))),
            ExprKind::Index(a, i) => tight(format!("{}[{}]", self.at(a, TIGHT), self.at(i, LOOSE))),
            ExprKind::Slice { base, lo, hi, inclusive } => tight(format!("{}[{}..{}{}]", self.at(base, TIGHT), self.end(lo), if inclusive { "=" } else { "" }, self.end(hi))),
            ExprKind::Range { lo, hi, inclusive } => (format!("{}..{}{}", self.end(lo), if inclusive { "=" } else { "" }, self.end(hi)), COMPARE),
            ExprKind::Adt { variant, fields, base } => {
                let Some(adt) = x.ty.erase_views().as_adt().and_then(|(d, _)| self.p.adts.get(&d).map(|a| (d, a))) else {
                    return tight("_".into());
                };
                let inits = &b.field_inits[fields];
                if adt.1.is_enum {
                    let v = adt.1.variants[variant as usize].name;
                    let inside = self.list(inits.iter().map(|f| f.value));
                    return tight(if inits.is_empty() { v.to_string() } else { format!("{v}({inside})") });
                }
                let mut all: Vec<String> = inits.iter().map(|f| format!("{}: {}", self.field(x.ty, 0, f.field), self.at(f.value, LOOSE))).collect();
                if base.is_some() {
                    all.push(format!("..{}", self.at(base, LOOSE)));
                }
                tight(format!("{} {{ {} }}", name(adt.0), all.join(", ")))
            }
            ExprKind::Tuple(l) => tight(format!("({})", self.list(b.expr_lists[l].iter().copied()))),
            ExprKind::Array(l) | ExprKind::VecLit(l) => tight(format!("[{}]", self.list(b.expr_lists[l].iter().copied()))),
            ExprKind::Repeat(a, n) => tight(format!("[{}; {}]", self.at(a, LOOSE), self.p.ty_str(n))),
            ExprKind::VecRepeat(a, n) => tight(format!("[{}; {}]", self.at(a, LOOSE), self.at(n, LOOSE))),
            ExprKind::Call { callee, args, .. } => {
                let args = &b.args[args];
                if let Callee::Fn { def, .. } | Callee::Trait { method: def, .. } = callee
                    && let (Some(op), [l, r]) = (self.compared(def), args)
                {
                    return (format!("{} {op} {}", self.at(l.value, 5), self.at(r.value, 5)), COMPARE);
                }
                let (f, own) = match callee {
                    Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. } => (name(def), self.p.fns.get(&def).is_some_and(|s| s.has_self)),
                    Callee::Value(f) => (self.at(f, TIGHT), false),
                };
                match args.split_first() {
                    Some((first, rest)) if own => tight(format!("{}.{f}({})", self.at(first.value, TIGHT), self.list(rest.iter().map(|a| a.value)))),
                    _ => tight(format!("{f}({})", self.list(args.iter().map(|a| a.value)))),
                }
            }
            ExprKind::Intrinsic { op, args, .. } => tight(format!("{}({})", op.stated(), self.list(b.expr_lists[args].iter().copied()))),
            ExprKind::Closure(c) if !matches!(b.exprs[b.closures[c].body].kind, ExprKind::Block { .. }) => {
                let c = &b.closures[c];
                let params: Vec<String> = c.params.iter().map(|p| if p.local.is_some() { self.local(p.local) } else { "_".into() }).collect();
                (format!("|{}| {}", params.join(", "), self.at(c.body, LOOSE)), LOOSE)
            }
            ExprKind::Block { stmts, tail } if stmts.is_empty() && tail.is_some() => self.expr(tail),
            ExprKind::If { cond, then, els } if els.is_some() => (format!("if {} {{ {} }} else {{ {} }}", self.at(cond, LOOSE), self.at(then, LOOSE), self.at(els, LOOSE)), LOOSE),
            ExprKind::Match { scrut, arms, .. } => {
                if let [only] = &b.arms[arms]
                    && let PatKind::Bind { local, .. } = b.pats[only.pat].kind
                    && b.locals[local].name.as_str().is_empty()
                {
                    let names = [(local, self.expr(scrut))].into_iter().chain(self.names.clone()).collect();
                    return Words { names: &names, ..*self }.expr(only.body);
                }
                let arms: Vec<String> = b.arms[arms].iter().map(|a| format!("{}{} => {}", self.pat(a.pat), if a.guard.is_some() { format!(" if {}", self.at(a.guard, LOOSE)) } else { String::new() }, self.at(a.body, LOOSE))).collect();
                (format!("match {} {{ {} }}", self.at(scrut, LOOSE), arms.join(", ")), LOOSE)
            }
            ExprKind::Quant { forall, var, body, .. } if let Some((of, item)) = self.item(var, body) => (format!("{} {} in {}: {}", if forall { "forall" } else { "exists" }, self.pat(item.pat), self.at(of, LOOSE), self.at(item.body, LOOSE)), LOOSE),
            ExprKind::Quant { forall, var, lo, hi, body } => {
                let over = if lo.is_some() { format!("{}..{}", self.end(lo), self.end(hi)) } else { self.p.ty_str(b.locals[var].ty) };
                (format!("{} {} in {over}: {}", if forall { "forall" } else { "exists" }, self.local(var), self.at(body, LOOSE)), LOOSE)
            }
            ExprKind::Old(a) => tight(format!("old({})", self.at(a, LOOSE))),
            _ => tight("_".into()),
        }
    }
    pub fn pat(&self, p: PatId) -> String {
        if p.is_none() {
            return "_".into();
        }
        let b = self.b;
        let q = b.pats[p];
        let list = |l: List<PatId>| b.pat_lists[l].iter().map(|p| self.pat(*p)).collect::<Vec<_>>();
        match q.kind {
            PatKind::Error | PatKind::Wild | PatKind::IterSeq { .. } => "_".into(),
            PatKind::Bind { local, sub } if sub.is_none() || matches!(b.pats[sub].kind, PatKind::Wild) => self.local(local),
            PatKind::Bind { local, sub } => match (self.local(local), self.pat(sub)) {
                (name, inside) if name == "_" => inside,
                (name, inside) if matches!(b.pats[sub].kind, PatKind::Or(_)) => format!("{name} @ ({inside})"),
                (name, inside) => format!("{name} @ {inside}"),
            },
            PatKind::Lit(e) => self.at(e, LOOSE),
            PatKind::Range { lo, hi, inclusive } => format!("{}..{}{}", self.end(lo), if inclusive { "=" } else { "" }, self.end(hi)),
            PatKind::Variant { variant, fields } => {
                let name = q.ty.erase_views().as_adt().and_then(|(d, _)| Some(self.p.adts.get(&d)?.variants[variant as usize].name.to_string())).unwrap_or("_".into());
                let inside: Vec<String> = b.field_pats[fields].iter().map(|f| self.pat(f.1)).collect();
                if inside.is_empty() { name } else { format!("{name}({})", inside.join(", ")) }
            }
            PatKind::Struct { fields } => format!("{{ {} }}", b.field_pats[fields].iter().map(|f| format!("{}: {}", self.field(q.ty, 0, f.0), self.pat(f.1))).collect::<Vec<_>>().join(", ")),
            PatKind::Tuple(l) => format!("({})", list(l).join(", ")),
            PatKind::ErrorCase { pat, .. } => self.pat(pat),
            PatKind::Seq { before, rest, has_rest, after } => {
                let mut all = list(before);
                if has_rest {
                    all.push(if rest.is_some() { format!("..{}", self.pat(rest)) } else { "..".into() });
                }
                all.extend(list(after));
                format!("[{}]", all.join(", "))
            }
            PatKind::Or(l) => list(l).join(" | "),
        }
    }
}

pub fn written(name: Symbol) -> String {
    name.as_str().split('#').next().unwrap_or_default().to_string()
}

pub fn shorten(s: String) -> String {
    match s.char_indices().nth(LONG) {
        Some((i, _)) => format!("{}…", &s[..i]),
        None => s,
    }
}
