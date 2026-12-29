use crate::cx::Cx;
use crate::grows::Drops;
use crate::kept::{Old, is_of_old_code};
use crate::layout::Lay;
use crate::lent::LetGo;
use crate::shape::Shapes;
use crate::turns::{Asked, Code, Habits, Paths};
use dream_base::hash::FxHasher;
use dream_base::par::{par_convert, par_map};
use dream_base::{FxHashMap, FxHashSet};
use dream_borrow::RunsBeside;
use dream_sema::resolve;
use dream_thir::reads::{Instead, Read, Reads, note, separately, unrecorded};
use dream_thir::{Bound, DefId, TraitRef, Ty, TyKind, Tys, subst_tys};
use std::collections::BTreeSet;
use std::hash::{BuildHasher, BuildHasherDefault};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::sync::{Arc, Mutex, MutexGuard};

const PARTS: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Question {
    Ways(Asked, Code),
    Habits(DefId),
    CleansUp(DefId),
    LetGo(DefId),
    SomeKeep,
    SomeMakeByHand,
    WhoKeeps,
    ModulesOf(DefId),
    Does(Asked, Code),
    IsTidy(DefId, bool),
    LetsGo(DefId, Tys),
    WhatItDrops(DefId),
    Drops(DefId, Tys, bool),
    ComesBack(DefId, Tys),
    Beside(DefId),
}
#[derive(Clone, PartialEq)]
pub(crate) enum Answer {
    Yes(bool),
    Ways(Arc<Paths>),
    Habits(Arc<Habits>),
    LetGo(Arc<LetGo>),
    Drops(Arc<Drops>),
    Who(Option<DefId>),
    Modules(Arc<BTreeSet<DefId>>),
    Beside(Arc<Vec<RunsBeside>>),
}
impl Answer {
    fn is_yes(&self) -> bool {
        matches!(self, Answer::Yes(true))
    }
}

pub(crate) type Asking = (bool, Question);

struct Noted {
    number: u32,
    known: Option<(Answer, Reads)>,
}

#[derive(Default)]
pub(crate) struct Notes {
    parts: [Mutex<FxHashMap<Asking, Noted>>; PARTS],
    count: AtomicU32,
}

impl Notes {
    fn part(&self, of: &Asking) -> MutexGuard<'_, FxHashMap<Asking, Noted>> {
        self.parts[(BuildHasherDefault::<FxHasher>::default().hash_one(of) >> 40) as usize % PARTS].lock().unwrap()
    }
    fn answer(&self, of: &Asking) -> Option<Answer> {
        let all = self.part(of);
        let n = all.get(of)?;
        let (answer, reads) = n.known.as_ref()?;
        if !reads.is_empty() {
            note(Read::note(n.number));
        }
        Some(answer.clone())
    }
    fn put(&self, of: Asking, new: (Answer, Reads)) -> Answer {
        let (answer, number) = self.settle(of, new);
        number.into_iter().for_each(note);
        answer
    }
    fn settle(&self, of: Asking, new: (Answer, Reads)) -> (Answer, Option<Read>) {
        let mut all = self.part(&of);
        let n = all.entry(of).or_insert_with(|| Noted { number: self.count.fetch_add(1, Relaxed), known: None });
        let (answer, reads) = n.known.get_or_insert(new);
        (answer.clone(), (!reads.is_empty()).then(|| Read::note(n.number)))
    }
    fn answers(&self) -> Vec<(Asking, Answer)> {
        self.parts.iter().flat_map(|part| part.lock().unwrap().iter().filter_map(|(of, n)| Some((*of, n.known.as_ref()?.0.clone()))).collect::<Vec<_>>()).collect()
    }
    pub fn each(&self, mut see: impl FnMut(&[Read], Asking)) {
        for part in &self.parts {
            part.lock().unwrap().iter().for_each(|(of, n)| n.known.iter().for_each(|k| see(&k.1, *of)));
        }
    }
    fn take(&self, of: &Asking) -> Option<(Read, (Answer, Reads))> {
        let mut all = self.part(of);
        let n = all.get_mut(of)?;
        Some((Read::note(n.number), n.known.take()?))
    }
}

impl Question {
    fn about(self) -> Option<DefId> {
        match self {
            Question::Ways(_, (d, _)) | Question::Does(_, (d, _)) | Question::Habits(d) | Question::CleansUp(d) | Question::LetGo(d) => Some(d),
            Question::ModulesOf(d) | Question::IsTidy(d, _) | Question::LetsGo(d, _) | Question::WhatItDrops(d) | Question::Drops(d, ..) | Question::ComesBack(d, _) | Question::Beside(d) => Some(d),
            Question::SomeKeep | Question::SomeMakeByHand | Question::WhoKeeps => None,
        }
    }
}

impl Cx<'_> {
    pub(crate) fn compare_what_is_kept(&self) {
        if std::env::var_os("DREAM_COMPARES_ANSWERS").is_none() {
            return;
        }
        let fresh = Cx::new(self.p, self.bodies, self.sources, self.opts);
        let is_there = |d: DefId| d.is_some() && self.p.has_body(d);
        for (d, old) in self.shared.infos.iter().map(|(d, old)| (DefId(d as u32), old)).filter(|x| is_there(x.0)) {
            let new = fresh.scanned(d);
            assert!(**old == *new, "an edit changed what is known of `{}`, and it was not looked at again\nkept: {:?}\nnow: {new:?}", self.p.path(d), **old);
        }
        for (d, old) in self.shared.shapes[0].iter().map(|(d, old)| (DefId(d as u32), old)).filter(|x| is_there(x.0)) {
            assert!(old.look_like(&Shapes::of(self.bodies, d, || fresh.scanned(d), &|| fresh.noticed(d), &|t| fresh.turns.may_show(t))), "an edit changed the closures of `{}`, and they were not looked at again", self.p.path(d));
        }
        let old_code = Old::default();
        let stands = |t: Ty| !is_of_old_code(t, self.p, &old_code);
        for old in self.shared.laid_out().into_iter().filter(|l| stands(l.ty)) {
            let new = fresh.layout(old.ty);
            let seen = |l: Lay| (l.size, l.align, l.ssa, l.dead, l.endless, format!("{:?} {:?}", l.comps, l.niche));
            assert!(seen(old) == seen(new), "an edit changed how `{:?}` is laid out, and it was not looked at again\nkept: {old:?}\nnow: {new:?}", old.ty);
        }
        for (all, now) in [(&self.t.boxed, Cx::is_boxed as fn(&Self, Ty) -> bool), (&self.t.ending, Cx::may_have_to_end)] {
            let kept: Vec<(Ty, bool)> = all.lock().unwrap().iter().map(|(t, known)| (*t, *known.answer_alone())).filter(|x| stands(x.0)).collect();
            for (t, old) in kept {
                assert!(now(&fresh, t) == old, "an edit changed what is known of the iterator `{t:?}`, and it was not asked again");
            }
        }
        for ((_, q), old) in self.shared.notes.answers().into_iter().filter(|((while_compiling, q), _)| !while_compiling && q.about().is_none_or(is_there)) {
            if self.can_be_asked(q, &old_code) {
                assert!(fresh.ask(q) == old, "an edit changed an answer, and it was not asked again: {q:?} about `{}`", q.about().map_or(String::new(), |d| self.p.path(d)));
            }
        }
    }
    fn ask(&self, q: Question) -> Answer {
        let of = (self.is_child(), q);
        self.shared.notes.answer(&of).unwrap_or_else(|| match q {
            Question::Does(asked, code) => self.find_a_way(asked, code),
            _ => self.shared.notes.put(of, separately(|| self.find(q))),
        })
    }
    fn find_a_way(&self, asked: Asked, code: Code) -> Answer {
        let (notes, of) = (&self.shared.notes, |code: Code| (self.is_child(), Question::Does(asked, code)));
        let mut seen = FxHashSet::default();
        let (found, reads) = separately(|| self.finds_a_way(asked, code, &mut seen, &|c| notes.answer(&of(c)).map(|a| a.is_yes())));
        let (answer, number) = notes.settle(of(code), (Answer::Yes(found), reads));
        number.into_iter().for_each(note);
        if !answer.is_yes() && !found {
            let rests_on: Vec<Read> = number.into_iter().collect();
            seen.into_iter().filter(|c| *c != code).for_each(|c| _ = notes.settle(of(c), (Answer::Yes(false), rests_on.clone().into())));
        }
        answer
    }
    fn find(&self, q: Question) -> Answer {
        match q {
            Question::Ways(asked, code) => Answer::Ways(Arc::new(self.find_paths(code, asked))),
            Question::Habits(d) => Answer::Habits(Arc::new(self.find_habits(d))),
            Question::LetGo(d) => Answer::LetGo(Arc::new(self.find_what_it_lets_go(d))),
            Question::CleansUp(d) => Answer::Yes(self.finds_it_cleans_up(d)),
            Question::SomeKeep => Answer::Yes(self.finds_some_that_keep()),
            Question::SomeMakeByHand => Answer::Yes(self.finds_some_that_make_by_hand()),
            Question::WhoKeeps => Answer::Who(self.finds_who_keeps()),
            Question::ModulesOf(main) => Answer::Modules(Arc::new(self.find_modules_of(main))),
            Question::Does(asked, code) => self.find_a_way(asked, code),
            Question::IsTidy(d, marks) => Answer::Yes(self.finds_it_tidy(d, marks)),
            Question::LetsGo(d, args) => Answer::Yes(self.finds_it_lets_go(d, args)),
            Question::WhatItDrops(d) => Answer::Drops(Arc::new(self.find_what_it_drops(d))),
            Question::Drops(d, args, has_turns) => Answer::Yes(self.finds_it_drops(d, args, has_turns)),
            Question::ComesBack(d, args) => Answer::Yes(self.finds_it_comes_back(d, args)),
            Question::Beside(d) => Answer::Beside(Arc::new(self.find_what_runs_beside(d))),
        }
    }
    pub(crate) fn is_so(&self, q: Question) -> bool {
        self.ask(q).is_yes()
    }
    pub(crate) fn paths(&self, code: Code, asked: Asked) -> Arc<Paths> {
        let Answer::Ways(found) = self.ask(Question::Ways(asked, code)) else { unreachable!() };
        found
    }
    pub(crate) fn habits(&self, d: DefId) -> Arc<Habits> {
        let Answer::Habits(found) = self.ask(Question::Habits(d)) else { unreachable!() };
        found
    }
    pub(crate) fn what_it_lets_go(&self, d: DefId) -> Arc<LetGo> {
        let Answer::LetGo(found) = self.ask(Question::LetGo(d)) else { unreachable!() };
        found
    }

    pub(crate) fn what_it_drops(&self, d: DefId) -> Arc<Drops> {
        let Answer::Drops(found) = self.ask(Question::WhatItDrops(d)) else { unreachable!() };
        found
    }

    pub(crate) fn closures_that_run_beside(&self, d: DefId) -> Arc<Vec<RunsBeside>> {
        let Answer::Beside(found) = self.ask(Question::Beside(d)) else { unreachable!() };
        found
    }

    pub(crate) fn who_keeps(&self) -> Option<DefId> {
        let Answer::Who(found) = self.ask(Question::WhoKeeps) else { unreachable!() };
        found
    }

    pub(crate) fn modules_of(&self, main: DefId) -> Arc<BTreeSet<DefId>> {
        let Answer::Modules(found) = self.ask(Question::ModulesOf(main)) else { unreachable!() };
        found
    }

    fn can_be_asked(&self, q: Question, of_old_code: &Old) -> bool {
        let (Question::LetsGo(d, args) | Question::Drops(d, args, _) | Question::ComesBack(d, args)) = q else { return true };
        let p = self.p;
        let keep = |bounds: &[Bound], args: Tys| bounds.iter().all(|b| resolve::holds(p, &[], b.ty.subst(args), TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, args) }));
        let breaks = |t: Ty| matches!(t.kind(), TyKind::Adt(d, args) if !keep(&p.adts[&d].generics.bounds, args));
        let stands = || !args.iter().any(|t| is_of_old_code(*t, p, of_old_code) || t.any(&mut |t| breaks(t))) && keep(p.bounds_of(d), args);
        unrecorded(Instead::AskedAnewEachTime, stands)
    }
    pub(crate) fn news(&self, changed: &[Read], on: impl Fn(&[Read]) -> Vec<Asking>) -> Vec<Read> {
        let mut seen: FxHashSet<Asking> = FxHashSet::default();
        let mut open: Vec<Option<(Read, Asking, Reads, Answer)>> = vec![];
        let mut places: FxHashMap<Read, usize> = FxHashMap::default();
        let mut front = changed.to_vec();
        while !front.is_empty() {
            let touched: Vec<Asking> = on(&front).into_iter().filter(|a| seen.insert(*a)).collect();
            front.clear();
            for (number, of, reads, answer) in par_map(touched.len(), 16, |i| self.shared.notes.take(&touched[i]).map(|(n, (answer, reads))| (n, touched[i], reads, answer))).into_iter().flatten() {
                places.insert(number, open.len());
                open.push(Some((number, of, reads, answer)));
                front.push(number);
            }
        }
        let mut waits = vec![0u32; open.len()];
        let mut above: Vec<Vec<usize>> = vec![vec![]; open.len()];
        for (i, (_, _, reads, _)) in open.iter().flatten().enumerate() {
            for below in reads.iter().filter_map(|r| places.get(r)).filter(|b| **b != i) {
                waits[i] += 1;
                above[*below].push(i);
            }
        }
        let of_old_code = Old::of(&self.shared, changed, &[]);
        let mut differ: FxHashSet<Read> = changed.iter().copied().collect();
        let mut ready: Vec<usize> = (0..open.len()).filter(|i| waits[*i] == 0).collect();
        while !ready.is_empty() {
            let questions = ready.iter().map(|i| open[*i].take().unwrap()).collect();
            let others = par_convert(questions, 8, |_, (number, of, reads, answer)| {
                if !of.0 && !reads.iter().any(|r| differ.contains(r)) {
                    self.shared.notes.put(of, (answer, reads));
                    return None;
                }
                (of.0 || !self.can_be_asked(of.1, &of_old_code) || self.ask(of.1) != answer).then_some(number)
            });
            differ.extend(others.into_iter().flatten());
            let done = std::mem::take(&mut ready);
            for i in done.into_iter().flat_map(|i| std::mem::take(&mut above[i])) {
                waits[i] -= 1;
                if waits[i] == 0 {
                    ready.push(i);
                }
            }
        }
        differ.extend(open.into_iter().flatten().map(|x| x.0));
        changed.iter().for_each(|r| _ = differ.remove(r));
        differ.into_iter().collect()
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn whoever_asks_apart_keeps_what_was_read_or_says_why_not() {
        let sources = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        for file in std::fs::read_dir(sources).unwrap().map(|f| f.unwrap().path()) {
            let text = std::fs::read_to_string(&file).unwrap();
            let own = text.split("#[cfg(test)]").next().unwrap();
            for (i, line) in own.lines().enumerate().filter(|(_, l)| ["separately(", "tracked("].iter().any(|asks| l.contains(asks))) {
                let is_kept = line.contains("reads)") || line.contains("(id, more)") || line.contains("notes.put(");
                assert!(is_kept, "{}:{}: what was read is thrown away; `unrecorded` says why that is right\n{line}", file.display(), i + 1);
            }
        }
    }
}
