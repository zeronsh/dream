use crate::{Class, Mark, Modifiers};
use dream_ast::{Token, TokenKind};
use dream_base::{FxHashSet, Span};
use dream_sema::uses::Meaning;
use dream_thir::{DefId, DefKind, FnFlavor, Program};

pub struct Meanings<'a> {
    pub program: &'a Program,
    pub names: &'a [(u32, Meaning)],
    pub moves: &'a [Span],
    pub first: DefId,
    errors: FxHashSet<DefId>,
}

pub fn failures(p: &Program, of: impl Iterator<Item = DefId>) -> Vec<(DefId, DefId)> {
    let mut found = vec![];
    for d in of {
        let closures = p.bodies.get(d).into_iter().flatten().flat_map(|b| b.closures.iter()).flat_map(|c| &c.fails);
        found.extend(p.fns.get(&d).into_iter().flat_map(|f| &f.fails).chain(closures).filter_map(|t| Some((t.as_adt()?.0, d))));
    }
    found.sort_unstable();
    found.dedup();
    found
}

fn errors_among(p: &Program, failures: &[(DefId, DefId)]) -> FxHashSet<DefId> {
    let mut found: FxHashSet<DefId> = failures.iter().map(|f| f.0).collect();
    let nested: Vec<DefId> = found.iter().filter_map(|d| p.adts.get(d)).flat_map(|a| &a.variants).flat_map(|v| &v.fields).filter_map(|f| f.ty.as_adt()).map(|a| a.0).filter(|d| p.path(*d).ends_with("Error")).collect();
    found.extend(nested);
    found
}

impl<'a> Meanings<'a> {
    pub fn new(program: &'a Program, names: &'a [(u32, Meaning)], moves: &'a [Span], first: DefId, failures: &[(DefId, DefId)]) -> Meanings<'a> {
        Meanings { program, names, moves, first, errors: errors_among(program, failures) }
    }

    fn definition(&self, d: DefId) -> Option<Mark> {
        let def = &self.program.defs[d];
        let class = match def.kind {
            DefKind::Module => Class::Module,
            DefKind::Struct | DefKind::Enum if self.errors.contains(&d) => Class::Error,
            DefKind::Struct | DefKind::Enum | DefKind::Alias => Class::Type,
            DefKind::Trait => Class::Trait,
            DefKind::Service => Class::Effect,
            DefKind::Fn if self.program.fns.get(&d).is_some_and(|f| f.flavor == FnFlavor::Macro) => Class::Macro,
            DefKind::Fn if def.parent.is_some() && matches!(self.program.defs[def.parent].kind, DefKind::Impl | DefKind::Trait | DefKind::Service) => Class::Method,
            DefKind::Fn | DefKind::Law => Class::Function,
            DefKind::Const => Class::Constant,
            DefKind::Impl | DefKind::Test | DefKind::Import => return None,
        };
        let modifiers = if d < self.first { Modifiers::STD } else { Modifiers::NONE };
        Some(Mark { class, modifiers })
    }

    fn mark(&self, meaning: Meaning) -> Option<Mark> {
        Some(match meaning {
            Meaning::Def(d) => self.definition(d)?,
            Meaning::Variant(d, _) => Mark { class: Class::Variant, modifiers: if d < self.first { Modifiers::STD } else { Modifiers::NONE } },
            Meaning::Field(..) => Class::Field.into(),
            Meaning::TypeParam => Class::TypeParam.into(),
            Meaning::Local { mutable, param, .. } => Mark { class: if param { Class::Parameter } else { Class::Variable }, modifiers: if mutable { Modifiers::MUTABLE } else { Modifiers::NONE } },
        })
    }

    pub fn refine(&self, tokens: &[Token], marks: &mut [Mark]) {
        let (Some(from), Some(to)) = (tokens.first().map(|t| t.lo), tokens.last().map(|t| t.hi)) else { return };
        let mut names = self.names[self.names.partition_point(|n| n.0 < from)..].iter().peekable();
        for (t, m) in tokens.iter().zip(marks.iter_mut()) {
            while names.next_if(|n| n.0 < t.lo).is_some() {}
            let mut meaning = None;
            while let Some(n) = names.next_if(|n| n.0 == t.lo) {
                meaning = meaning.filter(|_| !matches!(n.1, Meaning::Local { .. })).or(Some(n.1));
            }
            let fixed = matches!(m.class, Class::Macro | Class::Attribute | Class::Keyword | Class::Contract | Class::Receiver);
            if t.kind != TokenKind::Ident && !t.kind.is_keyword() || fixed {
                continue;
            }
            let own_field = m.class == Class::Field && m.modifiers.has(Modifiers::DECLARATION);
            if let Some(found) = meaning.and_then(|n| self.mark(n)).filter(|_| !own_field) {
                let declared = if m.modifiers.has(Modifiers::DECLARATION) { m.modifiers.0 } else { 0 };
                *m = Mark { class: if m.class == Class::Primitive { m.class } else { found.class }, modifiers: Modifiers(found.modifiers.0 | declared) };
            }
            if m.class == Class::Constant {
                m.modifiers = m.modifiers.with(Modifiers::READONLY);
            }
        }
        for span in self.moves.iter().filter(|s| from <= s.lo && s.hi <= to) {
            let i = tokens.partition_point(|t| t.hi < span.hi);
            let single = |k: TokenKind| matches!(k, TokenKind::Ident | TokenKind::Dot | TokenKind::Int);
            let first = tokens.partition_point(|t| t.lo < span.lo);
            if tokens.get(first..=i).is_some_and(|ts| ts.iter().all(|t| single(t.kind))) {
                marks[first..=i].iter_mut().filter(|m| matches!(m.class, Class::Variable | Class::Parameter | Class::Field)).for_each(|m| m.modifiers = m.modifiers.with(Modifiers::MOVED));
            }
        }
    }
}

