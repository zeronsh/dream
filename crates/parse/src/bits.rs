use super::*;
use c::Weave;
use dream_ast::attribute::C_STRUCT;
use dream_base::word::OTHER_BITS_ON_WINDOWS;

#[derive(Clone, Copy)]
struct Number {
    name: &'static str,
    bytes: u64,
    signed: bool,
}

struct Member {
    name: Name,
    ty: Vec<Token>,
    at: Option<At>,
}
#[derive(Clone, Copy)]
struct At {
    of: Number,
    first: u64,
    width: u64,
}

struct Unit {
    start: u64,
    bytes: u64,
}

#[derive(Clone, Copy)]
struct Run {
    before: u64,
    first: u64,
    to: u64,
}
impl Run {
    fn units(self, widest: u64, out: &mut Vec<Result<usize, Unit>>) {
        let most = |at: u64| [8, 4, 2, 1].into_iter().find(|b| *b <= widest && at % b == 0 && at + b <= self.to).unwrap_or(1);
        let mut at = if self.before.next_multiple_of(most(self.first)) == self.first { self.first } else { self.before };
        while at < self.to {
            let bytes = most(at);
            out.push(Err(Unit { start: at * 8, bytes }));
            at += bytes;
        }
    }
}

fn stands_for(runs: &[Result<usize, Run>], widest: u64) -> Vec<Result<usize, Unit>> {
    let mut out = vec![];
    for run in runs {
        match run {
            Ok(member) => out.push(Ok(*member)),
            Err(run) => run.units(widest, &mut out),
        }
    }
    out
}

impl Unit {
    fn ty(&self) -> &'static str {
        match self.bytes {
            1 => "u8",
            2 => "u16",
            4 => "u32",
            _ => "u64",
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
struct Pen {
    bit: u64,
    unit: Option<(u64, u64)>,
}
impl Pen {
    fn end(self) -> u64 {
        self.unit.map_or(self.bit, |(start, bits)| start + bits)
    }
    fn put(&mut self, bits: u64, width: u64, packed: bool, windows: bool) -> u64 {
        if windows {
            let align = if packed { 8 } else { bits };
            let fits = self.unit.is_some_and(|(start, size)| size == bits && self.bit + width <= start + size);
            if width == 0 {
                self.bit = if self.unit.is_some() { self.end().next_multiple_of(align) } else { self.bit };
                self.unit = None;
                return self.bit;
            }
            if !fits {
                self.bit = self.end().next_multiple_of(align);
                self.unit = Some((self.bit, bits));
            }
        } else if width == 0 {
            self.bit = self.bit.next_multiple_of(bits);
        } else if !packed && self.bit / bits != (self.bit + width - 1) / bits {
            self.bit = self.bit.next_multiple_of(bits);
        }
        let at = self.bit;
        self.bit += width;
        at
    }
    fn member(&mut self, size: u64, align: u64) {
        self.bit = self.end().next_multiple_of(8 * align) + 8 * size;
        self.unit = None;
    }
}

fn number(name: &str) -> Option<Number> {
    let word = dream_base::word::bits() as u64 / 8;
    let all = [("u8", 1, false), ("u16", 2, false), ("u32", 4, false), ("u64", 8, false), ("usize", word, false), ("i8", 1, true), ("i16", 2, true), ("i32", 4, true), ("i64", 8, true), ("isize", word, true), ("bool", 1, false)];
    all.into_iter().find(|n| n.0 == name).map(|(name, bytes, signed)| Number { name, bytes, signed })
}

fn number_of(p: &Parser<'_>, ty: TyId) -> Option<Number> {
    match p.ast.tys[ty].kind {
        TyKind::Path(path) => number(base_name(p.ast.single_ident(path)?.sym)),
        _ => None,
    }
}

impl Parser<'_> {
    pub(crate) fn has_bits(&self, fields: List<FieldDecl>) -> bool {
        self.ast.fields[fields].iter().any(|f| self.bits_of(f).is_some())
    }
    fn bits_of(&self, f: &FieldDecl) -> Option<Attr> {
        self.ast.attrs[f.attrs].iter().find(|a| a.name.sym == sym::BITS).copied()
    }
    fn is_address(&self, ty: TyId) -> bool {
        let TyKind::Path(p) = self.ast.tys[ty].kind else { return false };
        self.ast.segs[p.segs].last().is_some_and(|s| matches!(s.name.sym.as_str().split('#').next(), Some("ptr" | "CStr" | "WStr" | "Function")))
    }
    fn size_in_c(&self, ty: TyId) -> Option<(u64, u64)> {
        let word = dream_base::word::bits() as u64 / 8;
        match self.ast.tys[ty].kind {
            TyKind::Path(p) => {
                let name = self.ast.segs[p.segs].last()?.name.sym;
                let name = name.as_str();
                let name = name.split('#').next().unwrap_or(name);
                match name {
                    "f16" => Some((2, 2)),
                    "f32" | "char" => Some((4, 4)),
                    "f64" => Some((8, 8)),
                    "Option" => match self.ast.generic_args[self.ast.segs[p.segs].last()?.args] {
                        [GenericArg::Ty(of)] if self.is_address(of) => Some((word, word)),
                        _ => None,
                    },
                    "ptr" | "CStr" | "WStr" | "Function" => Some((word, word)),
                    _ => number(name).map(|n| (n.bytes, n.bytes)),
                }
            }
            TyKind::Option(of) if self.is_address(of) => Some((word, word)),
            TyKind::Array(of, count) => {
                let ExprKind::Int { value, .. } = self.ast.exprs[count].kind else { return None };
                self.size_in_c(of).and_then(|(size, align)| Some((size.checked_mul(value)?, align)))
            }
            _ => None,
        }
    }

    pub(crate) fn with_bits(&mut self, name: Name, fields: List<FieldDecl>, is_packed: bool, (attrs, is_pub, start, s): (List<Attr>, bool, usize, Span), out: &mut Vec<ItemId>) -> R<()> {
        let (mut whole, mut in_c): (Vec<(u64, u64)>, Vec<String>) = (vec![], vec![]);
        let (mut pen, mut windows) = (Pen { bit: 0, unit: None }, Pen { bit: 0, unit: None });
        let mut is_known: Result<(), Name> = Ok(());
        let (mut align, mut differs, mut end, mut largest, mut hidden) = (1, false, 0, 1, None::<(Span, Number)>);
        let mut members: Vec<Member> = vec![];
        let mut runs: Vec<Result<usize, Run>> = vec![];
        let mut goes_on = false;
        for f in self.ast.fields[fields].to_vec() {
            let span = self.ast.tys[f.ty].span;
            let ty: Vec<Token> = self.toks[start..self.i].iter().filter(|t| t.lo >= span.lo && t.hi <= span.hi).copied().collect();
            let Some(bits) = self.bits_of(&f) else {
                match self.size_in_c(f.ty) {
                    Some((size, own)) => {
                        let own = if is_packed { 1 } else { own };
                        pen.member(size, own);
                        windows.member(size, own);
                        end = pen.bit;
                        if !ty.iter().any(|t| t.kind == Ident && matches!(t.sym().as_str(), "f16" | "f32" | "f64")) {
                            whole.push((end - size * 8, end));
                        }
                        largest = largest.max(own);
                        differs |= pen.bit != windows.bit;
                    }
                    None if is_known.is_ok() => is_known = Err(f.name),
                    None => {}
                }
                runs.push(Ok(members.len()));
                goes_on = false;
                in_c.push(f.name.sym.to_string());
                members.push(Member { name: f.name, ty, at: None });
                continue;
            };
            if let Err(before) = is_known {
                return self.err("E0717", bits.span, format!("where these bits lie depends on the size of `{}`, and the size of its type is not known here: only numbers, pointers and arrays of them stand before bits", before.sym));
            }
            let Some(of) = number_of(self, f.ty) else { return self.err("E0717", span, "bits are read as a whole number or a `bool`: `@bits(3) kind: u32`") };
            let width = match self.ast.expr_lists[bits.args] {
                [e] => if let ExprKind::Int { value, .. } = self.ast.exprs[e].kind { Some(value) } else { None },
                _ => None,
            };
            let most = if of.name == "bool" { 1 } else { of.bytes * 8 };
            let Some(width) = width.filter(|w| *w <= most) else { return self.err("E0717", bits.span, format!("`@bits` takes how many bits C gives the field, at most {most} of `{}`", of.name)) };
            let is_named = f.name.sym != sym::UNDERSCORE;
            if width == 0 && is_named {
                return self.err("E0717", f.name.span, "0 bits begin a new unit and hold nothing: write `@bits(0) _: u32`");
            }
            let first = pen.put(of.bytes * 8, width, is_packed, false);
            differs |= width > 0 && windows.put(of.bytes * 8, width, is_packed, true) != first;
            if width == 0 {
                windows.put(of.bytes * 8, 0, is_packed, true);
            }
            if is_named && !is_packed {
                align = align.max(of.bytes);
            } else if (!is_packed || width == 0) && hidden.is_none_or(|(_, h)| h.bytes < of.bytes) {
                hidden = Some((span, of));
            }
            let to = pen.bit.div_ceil(8);
            match runs.last_mut() {
                Some(Err(run)) if goes_on && width > 0 => run.to = run.to.max(to),
                _ if to * 8 > end => runs.push(Err(Run { before: end / 8, first: if width > 0 { (first / 8).max(end / 8) } else { end / 8 }, to })),
                _ => {}
            }
            goes_on = width > 0;
            in_c.push(format!("{} {} {width}", f.name.sym, of.name));
            end = end.max(to * 8);
            if is_named {
                whole.push((first, first + width));
                members.push(Member { name: f.name, ty, at: Some(At { of, first, width }) });
            }
        }
        differs |= pen.bit.div_ceil(8) != windows.end().div_ceil(8);
        let given = self.ast.attrs[attrs].iter().find(|a| a.name.sym == sym::ALIGN).and_then(|a| match self.ast.expr_lists[a.args] {
            [e] => if let ExprKind::Int { value, .. } = self.ast.exprs[e].kind { Some(value) } else { None },
            _ => None,
        });
        let align = align.max(given.unwrap_or(1));
        let widest = if is_packed { 8 } else { align.max(largest) };
        let counts = |eight: u64| whole.iter().any(|(from, to)| *from < (eight + 1) * 64 && *to > eight * 64);
        let passed_otherwise = |stands: &[Result<usize, Unit>]| end <= 128 && stands.iter().filter_map(|s| s.as_ref().err()).any(|u| !counts(u.start / 64));
        let mut stands = stands_for(&runs, widest);
        if passed_otherwise(&stands)
            && !is_packed
            && let Some(Err(last)) = runs.last_mut()
        {
            last.to = last.to.next_multiple_of(widest);
            stands = stands_for(&runs, widest);
        }
        if passed_otherwise(&stands) {
            return self.err("E0717", name.span, "C passes these bits, which have no name, in other registers than bits that have one: give them a name");
        }
        if let Some((span, of)) = hidden.filter(|h| h.1.bytes > align.max(largest)) {
            return self.err("E0717", span, format!("because of this field C aligns the struct to {} bytes on ARM and to less on x86-64, so one declaration cannot be right for both", of.bytes));
        }

        let units: Vec<&Unit> = stands.iter().filter_map(|s| s.as_ref().err()).collect();
        let unit_name = |u: &Unit| format!("bits_{}{}", u.start / 8, if differs { OTHER_BITS_ON_WINDOWS } else { "" });
        let mut w = Weave::new(name.span);
        if align > 1 {
            w.text(&format!("@align({align})"));
        }
        w.text(if is_pub { "pub" } else { "" }).text("struct").name(name).text("{");
        for s in &stands {
            match s {
                Ok(m) => w.text("\n").name(members[*m].name).text(":").written(&members[*m].ty).text(","),
                Err(u) => w.text(&format!("\n{}: {},", unit_name(u), u.ty())),
            };
        }
        w.text("}\nimpl").name(name).text("{\n");
        let limits = |w: &mut Weave, a: At, value: Name| {
            if a.of.signed {
                w.text(&format!("-{} <=", 1u64 << (a.width - 1))).name(value).text("&&").name(value).text(&format!("< {}", 1u64 << (a.width - 1)));
            } else {
                w.name(value).text(&format!("< {}", 1u64 << a.width));
            }
        };
        let is_limited = |a: &At| a.of.name != "bool" && a.width < a.of.bytes * 8;
        for m in &members {
            let Some(a) = m.at else { continue };
            let mask = if a.width == 64 { u64::MAX } else { (1 << a.width) - 1 };
            let over = || units.iter().filter(|u| u.start < a.first + a.width && a.first < u.start + u.bytes * 8);
            let bits = if a.of.bytes <= 4 && over().count() == 1 && over().all(|u| u.bytes <= 4) { 32 } else { 64 };
            w.text("\n@inline pub fn").name(m.name).text("(self) ->").text(a.of.name).text("{ let all = (");
            for (i, u) in over().enumerate() {
                let (shift, by) = if a.first >= u.start { (">>", a.first - u.start) } else { ("<<", u.start - a.first) };
                w.text(&format!("{} (self.{} as u{bits}) {shift} {by}", if i > 0 { "|" } else { "" }, unit_name(u)));
            }
            w.text(&format!(") & {mask:#x}"));
            match (a.of.name, a.of.signed) {
                ("bool", _) => w.text("\nall != 0 }"),
                (ty, true) => w.text(&format!("\n((all << {0}) as i{bits} >> {0}) as {ty} }}", bits - a.width)),
                (ty, false) => w.text(&format!("\nall as {ty} }}")),
            };
            let set = Name { sym: Symbol::intern(&format!("set_{}", m.name.sym)), span: m.name.span };
            let value = Name { sym: Symbol::intern("value"), span: m.name.span };
            w.text("\n@inline pub fn").name(set).text("(mut self, value:").text(a.of.name).text(")");
            if is_limited(&a) {
                w.text("requires");
                limits(&mut w, a, value);
            }
            w.text(&format!("{{ let bits = value as u{bits} & {mask:#x}"));
            for u in over() {
                let (keep, shifted) = if a.first >= u.start { (mask << (a.first - u.start), format!("bits << {}", a.first - u.start)) } else { (mask >> (u.start - a.first), format!("bits >> {}", u.start - a.first)) };
                let whole = u64::MAX >> (64 - u.bytes * 8);
                w.text(&format!("\nself.{0} = (self.{0} as u{bits} & {1:#x} | {shifted}) as {2}", unit_name(u), whole & !keep, u.ty()));
            }
            w.text("}");
        }
        let has = |m: &Member, name: &str| m.ty.iter().any(|t| t.kind == Ident && t.sym().as_str() == name);
        let begins_empty = |m: &Member| has(m, "ptr") && (has(m, "Option") || m.ty.last().is_some_and(|t| t.kind == Question));
        let can_be_made = members.iter().all(|m| begins_empty(m) || !has(m, "ptr"));
        if can_be_made {
            let new = Name { sym: Symbol::intern("new"), span: Span::NONE };
            w.text("\n@inline pub fn").name(new).text("(");
            for m in members.iter().filter(|m| !begins_empty(m)) {
                w.name(m.name).text(":").written(&m.ty).text(",");
            }
            w.text(") ->").name(name);
            for (n, a) in members.iter().filter_map(|m| Some((m.name, m.at?))).filter(|m| is_limited(&m.1)) {
                w.text("\nrequires");
                limits(&mut w, a, n);
            }
            w.text("{ var made_of_bits =").name(name).text("{");
            for s in &stands {
                match s {
                    Ok(m) if begins_empty(&members[*m]) => w.name(members[*m].name).text(": None,"),
                    Ok(m) => w.name(members[*m].name).text(":").name(members[*m].name).text(","),
                    Err(u) => w.text(&format!("{}: 0,", unit_name(u))),
                };
            }
            w.text("}");
            for m in members.iter().filter(|m| m.at.is_some()) {
                let set = Name { sym: Symbol::intern(&format!("set_{}", m.name.sym)), span: m.name.span };
                w.text("\nmade_of_bits.").name(set).text("(").name(m.name).text(")");
            }
            w.text("\nmade_of_bits }");
        }
        w.text("\n}\n");
        let tokens = TokenRange { start: start as u32, end: self.i as u32 };
        let first = out.len();
        self.woven(w, tokens, &[(0, C_STRUCT)], out);
        if let Some(i) = out.get(first).copied() {
            let own = self.ast.attrs[self.ast.items[i].attrs].to_vec();
            let all: Vec<Attr> = self.ast.attrs[attrs].iter().filter(|a| a.name.sym != sym::ALIGN).copied().chain(own).collect();
            let all = self.ast.attrs.extend(all);
            let as_in_c = self.made(ExprKind::Str(Symbol::intern(&in_c.join(";"))), name.span);
            let as_in_c = self.ast.expr_lists.extend([as_in_c]);
            self.ast.items[i].attrs = self.marked_with(all, sym::BITS_OF_C, as_in_c, name.span);
            self.ast.items[i].span = self.spanning(s);
        }
        Ok(())
    }
}
