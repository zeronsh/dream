use super::*;
use crate::resolve;

const COUNTED: [&str; 14] = ["index", "id", "i", "gid", "tid", "position", "global_id", "thread_id", "vertex_id", "vertex_index", "instance_index", "gl_GlobalInvocationID", "gl_VertexIndex", "gl_VertexID"];

fn last_name(name: Symbol) -> &'static str {
    let name = name.as_str();
    let name = name.split('#').next().unwrap_or(name);
    name.rsplit('.').next().unwrap_or(name)
}

impl Fcx<'_> {
    pub(super) fn was_refused(&self, d: DefId) -> bool {
        let source = self.cx.src[d];
        let a = &self.cx.asts[source.ast as usize];
        a.attrs[a.items[source.item].attrs].iter().any(|x| x.refused)
    }

    pub(super) fn is_refused_function(&self, member: Span) -> bool {
        let before = self.cx.sm.text(Span::new(member.lo.saturating_sub(MOST_OF_A_NAME), member.lo));
        let Some(before) = before.trim_end().strip_suffix('.') else { return false };
        let word = before.trim_end();
        let word = &word[word.rfind(|c: char| !c.is_alphanumeric() && c != '_').map_or(0, |i| i + word[i..].chars().next().map_or(1, char::len_utf8))..];
        let found = self.cx.lookup(self.scope, Symbol::intern(word), VAL).val;
        found.is_some() && self.cx.p.defs[found].kind == DefKind::Fn && self.was_refused(found)
    }

    pub(super) fn card_stage(&self) -> Option<&'static str> {
        let owner = &self.cx.p.defs[self.owner];
        if owner.kind != DefKind::Fn {
            return None;
        }
        let source = self.cx.src[self.owner];
        let a = &self.cx.asts[source.ast as usize];
        let names = a.attrs[a.items[source.item].attrs].iter().filter(|x| x.applied).map(|x| last_name(x.name.sym));
        let stage = names.into_iter().find(|n| ["kernel", "vertex", "fragment"].contains(n))?;
        let given = Symbol::intern(&format!("{}_given", owner.name));
        self.cx.lookup(self.scope, given, TY).ty.is_some().then_some(stage)
    }

    pub(super) fn without_a_service(&self, d: Diag, service: &str) -> Option<Diag> {
        self.card_stage()?;
        let instead = match service {
            "Alloc" => "nothing there makes lists or texts: a buffer that was made before takes what is written, and what is needed only inside of the function is an array of a fixed length, such as `[f32; 16]`",
            "Out" => "write the number into a buffer, and print it after the card has finished",
            _ => "ask for it before, and hand over what it gives",
        };
        Some(d.note(format!("a graphics card has no `{service}`: {instead}")))
    }

    pub(super) fn counted(&self, d: Diag, name: Symbol) -> Diag {
        if !COUNTED.contains(&name.as_str()) {
            return d;
        }
        match self.card_stage() {
            Some("kernel") => d.note("a kernel learns which run it is from a parameter `at: shader.At`: `at.index`"),
            Some("vertex") => d.note("a vertex learns its number from a parameter `c: shader.Corner`: `c.vertex`, and `c.instance` for the copy"),
            _ => d,
        }
    }

    fn of_shaders(&self, t: Ty) -> Option<(&'static str, Tys)> {
        let (a, args) = t.as_adt()?;
        let of = self.cx.p.defs[a].parent;
        let is_ours = self.cx.in_std(a) && of.is_some() && self.cx.p.defs[of].name.as_str() == "shader";
        is_ours.then(|| (self.cx.name(a).as_str(), args))
    }

    pub(super) fn wrong_shader(&self, want: Ty, got: Ty) -> Option<String> {
        const DRAWN: [&str; 2] = ["Points", "Colors"];
        let (wanted, found) = (self.of_shaders(want), self.of_shaders(got));
        if let Some(("At", _)) = found
            && want.is_numeric()
        {
            return Some("`.index` is the number of this run, a `u32`".into());
        }
        let (wanted, args) = wanted?;
        let is_started = wanted == "Run" || DRAWN.contains(&wanted);
        match found {
            _ if !is_started => None,
            None if matches!(got.kind(), TyKind::Fn(_)) || got == Ty::UNIT => Some("the program does not call a function of the graphics card itself: `name.with(..)` says what it runs with".into()),
            Some((n, _)) if wanted == "Run" && DRAWN.contains(&n) => Some("`run` starts a `@shader.kernel`; a `@shader.vertex` and a `@shader.fragment` belong into a pass: `pass.paint(vertex.with(..), fragment.with(..), 3)`".into()),
            Some(("Run", _)) => Some("a pass draws with a `@shader.vertex` and a `@shader.fragment`; a `@shader.kernel` is started with `run` between `gpu.begin().compute()` and `end()`".into()),
            Some((n, _)) if DRAWN.contains(&n) && n != wanted => Some("the `@shader.vertex` comes first, then the `@shader.fragment`".into()),
            Some(("Shader", _)) => Some("`code()` is what the graphics card is given to read: `name.with(..)` says what the function runs with".into()),
            Some((n, others)) if n == wanted && args.first() != others.first() => {
                let (passed, taken) = if wanted == "Colors" { (args[0], others[0]) } else { (others[0], args[0]) };
                Some(format!("the vertex passes on `{}`, and the fragment takes `{}` as its first parameter: both must be the same type", self.show(passed), self.show(taken)))
            }
            _ => None,
        }
    }

    pub(super) fn unfit_for_a_buffer(&self, ty: Ty, t: TraitRef, args: Tys) -> Option<String> {
        let (item, name) = (*args.first()?, self.cx.name(t.def));
        if !self.cx.in_std(t.def) || !["Held", "Kept"].contains(&name.as_str()) {
            return None;
        }
        if resolve::is_wordwise(&self.cx.p, item) {
            let is_here = matches!(ty.kind(), TyKind::Array(..) | TyKind::Slice(_)) || self.is_lang(ty, self.cx.lang.vec);
            return (name.as_str() == "Kept" && is_here).then(|| "a kernel changes what lies on the graphics card: make a buffer there, `var out = gpu.buffer(values)`, give it as `mut out`, and read it after the work was sent".into());
        }
        let shown = self.show(item);
        Some(match item.as_adt() {
            Some((a, _)) if self.cx.p.adts.get(&a).is_some_and(|x| !x.is_enum && !x.ordered) => format!("a buffer holds the fields in the order they are written: put `@ordered` above `struct {shown}`"),
            _ => format!("`{shown}` does not fit into a buffer: {}", resolve::WORDWISE_RULE),
        })
    }

    pub(super) fn implemented_otherwise(&self, ty: Ty, t: TraitRef) -> Option<String> {
        let is_for_cards = self.cx.in_std(t.def) && ["Held", "Kept"].contains(&self.cx.name(t.def).as_str());
        let (a, args) = ty.as_adt()?;
        let all = self.cx.p.impls_of_trait.get(&t.def)?.iter().filter_map(|i| self.cx.p.impls.get(i));
        let mut shown: Vec<String> = all
            .filter_map(|i| {
                let ImplOf::Trait(of) = i.of else { return None };
                let (b, given) = i.ty.as_adt()?;
                let is_plain = a == b && given.iter().enumerate().all(|(k, g)| matches!(g.kind(), TyKind::Param(n, _) if n as usize == k));
                (is_plain && !of.args.is_empty()).then(|| of.args.iter().map(|x| self.show(x.subst(args))).collect::<Vec<_>>().join(", "))
            })
            .collect();
        shown.sort();
        shown.truncate(3);
        let name = self.cx.name(t.def);
        if is_for_cards && let [held] = &shown[..] && *held != self.show(t.args[0]) {
            return Some(format!("it holds `{held}`, and the function of the graphics card takes `{}`: both must be the same type", self.show(t.args[0])));
        }
        (!shown.is_empty()).then(|| format!("it implements {}", shown.iter().map(|s| format!("`{name}<{s}>`")).collect::<Vec<_>>().join(", ")))
    }

    pub(super) fn wrong_sizes(&self, a: Ty, b: Ty) -> Option<String> {
        let part = |t: Ty| match t.kind() {
            TyKind::Array(x, n) => Some((x, n)),
            _ => None,
        };
        let (row, _) = part(a)?;
        let ((number, wide), (of, given)) = (part(row)?, part(b)?);
        let (wide, given) = (wide.as_const()?, given.as_const()?);
        if number != of || !number.is_float() || wide == given {
            return None;
        }
        Some(if (given, wide) == (3, 4) { "a matrix of four columns takes four numbers: `[v.x, v.y, v.z, 1.0]` for a place, with `0.0` at the end for a direction".to_string() } else { format!("this matrix takes a vector of {wide} numbers") })
    }
}

const MOST_OF_A_NAME: u32 = 128;
