use crate::cx::{Cx, MODULE, Names, ScopeId, TY, VAL, VARIANT};
use crate::types::TyEnv;
use crate::uses::{Meaning, Uses};
use dream_ast::Ident;
use dream_base::packages::Reach;
use dream_base::{FxHashSet, Symbol};
use dream_thir::DefId;
use std::sync::Mutex;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Member,
    Value,
    Type,
    Pattern,
    Field,
    Import,
}

#[derive(Clone, Debug)]
pub struct Choice {
    pub name: Symbol,
    pub meaning: Option<Meaning>,
    pub ty: Option<String>,
    pub distance: u8,
}

#[derive(Debug)]
pub struct Choices {
    pub place: Place,
    pub all: Vec<Choice>,
}

#[derive(Default)]
pub struct Cursor {
    at: Vec<u32>,
    found: Mutex<Option<Choices>>,
}

pub const NEAR: u8 = 0;
pub const HERE: u8 = 1;
pub const MODULE_WIDE: u8 = 2;
pub const EVERYWHERE: u8 = 3;

const PRIMITIVES: [&str; 19] = ["i64", "u64", "i32", "u32", "usize", "u8", "bool", "str", "char", "f64", "i8", "i16", "isize", "u16", "f32", "f16", "never", "Self", "Simd"];

impl Uses {
    pub fn asking(at: Vec<u32>) -> Uses {
        let mut uses = Uses::default();
        uses.cursor.at = at;
        uses
    }
    pub fn take_choices(&self) -> Option<Choices> {
        self.cursor.found.lock().unwrap().take()
    }
}

impl Choice {
    pub fn of(name: Symbol, meaning: Meaning, distance: u8) -> Choice {
        Choice { name, meaning: Some(meaning), ty: None, distance }
    }
}

impl Cx<'_> {
    pub fn asks(&self, name: Ident) -> bool {
        self.uses.is_some_and(|u| u.cursor.at.contains(&name.span.lo))
    }
    pub fn offer(&self, place: Place, mut all: Vec<Choice>) {
        let Some(uses) = self.uses else { return };
        let mut seen = FxHashSet::default();
        all.retain(|c| !c.name.as_str().contains('#') && seen.insert(c.name));
        let mut found = uses.cursor.found.lock().unwrap();
        if found.as_ref().is_none_or(|f| f.all.is_empty()) {
            *found = Some(Choices { place, all });
        }
    }

    fn choice(&self, home: DefId, name: Symbol, n: Names, ns: u8, distance: u8) -> Option<Choice> {
        if ns & VARIANT != 0 && n.variant.0.is_some() {
            return Some(Choice::of(name, Meaning::Variant(n.variant.0, n.variant.1), distance));
        }
        let kinds = [(VAL, n.val), (TY, n.ty), (MODULE, n.module)];
        let d = kinds.into_iter().find(|(k, d)| ns & k != 0 && d.is_some())?.1;
        self.may_use(d, home).then(|| Choice::of(name, Meaning::Def(d), distance))
    }
    pub fn names_around(&self, mut s: ScopeId, ns: u8) -> Vec<Choice> {
        let home = self.scopes[s].module;
        let mut out = vec![];
        while s.is_some() {
            let scope = &self.scopes[s];
            let distance = if s == self.prelude { EVERYWHERE } else if self.module_scope.get(&home) == Some(&s) { MODULE_WIDE } else { HERE };
            out.extend(scope.names.iter().filter_map(|(k, n)| self.choice(home, *k, *n, ns, distance)));
            s = scope.parent;
        }
        out
    }
    pub fn names_of(&self, home: DefId, module: DefId, ns: u8) -> Vec<Choice> {
        let names = &self.scopes[self.module_scope[&module]].names;
        let visible = |n: &Names| if home == module { *n } else { n.only_exported() };
        let open = |n: Names| if n.module.is_some() && !self.sm.packages.sees(self.module_name_of(home), &self.p.path(n.module)) { Names { module: DefId::NONE, ..n } } else { n };
        names.iter().filter_map(|(k, n)| self.choice(home, *k, open(visible(n)), ns, HERE)).collect()
    }
    pub fn root_modules(&self, home: DefId) -> Vec<Choice> {
        let known = |n: Symbol| match self.reach(home, n) {
            Reach::Module(global) => self.modules.get(&Symbol::intern(&global)),
            _ => None,
        };
        self.first_names(home).into_iter().filter_map(|n| Some(Choice::of(n, Meaning::Def(*known(n)?), HERE))).collect()
    }

    pub fn offer_types(&self, env: TyEnv) {
        let mut all: Vec<Choice> = env.generics.params.iter().map(|g| Choice::of(g.name, Meaning::TypeParam, HERE)).collect();
        all.extend(self.names_around(env.scope, TY | MODULE));
        all.extend(self.primitives(env.self_ty.is_some()));
        self.offer(Place::Type, all);
    }
    pub fn primitives(&self, with_self: bool) -> impl Iterator<Item = Choice> {
        PRIMITIVES.iter().filter(move |n| **n != "Self" || with_self).map(|n| Choice { name: Symbol::intern(n), meaning: None, ty: None, distance: EVERYWHERE })
    }
}
