use crate::cx::Cx;
use crate::grows::Drops;
use crate::kept::is_of_old_code;
use crate::lent::LetGo;
use crate::turns::{Asked, Code, Habits, Paths};
use dream_base::hash::FxHasher;
use dream_base::{FxHashMap, FxHashSet};
use dream_sema::resolve;
use dream_thir::reads::{Read, Reads, What, note, separately};
use dream_thir::{Bound, DefId, TraitRef, Ty, TyKind, Tys, subst_tys};
use std::collections::BTreeSet;
use std::hash::{BuildHasher, BuildHasherDefault};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::sync::{Arc, Mutex, MutexGuard};

const PARTS: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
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

impl Cx<'_> {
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

    pub(crate) fn who_keeps(&self) -> Option<DefId> {
        let Answer::Who(found) = self.ask(Question::WhoKeeps) else { unreachable!() };
        found
    }

    pub(crate) fn modules_of(&self, main: DefId) -> Arc<BTreeSet<DefId>> {
        let Answer::Modules(found) = self.ask(Question::ModulesOf(main)) else { unreachable!() };
        found
    }

    fn can_be_asked(&self, q: Question, changed: &[Read]) -> bool {
        let (Question::LetsGo(d, args) | Question::Drops(d, args, _) | Question::ComesBack(d, args)) = q else { return true };
        let p = self.p;
        let is_changed = |d: DefId| changed.iter().any(|r| matches!(r.what(), What::Body(x) | What::Around(x) if x == d));
        let keep = |bounds: &[Bound], args: Tys| bounds.iter().all(|b| resolve::holds(p, &[], b.ty.subst(args), TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, args) }));
        let breaks = |t: Ty| matches!(t.kind(), TyKind::Adt(d, args) if !keep(&p.adts[&d].generics.bounds, args));
        let stands = || !args.iter().any(|t| is_of_old_code(*t, p, &is_changed) || t.any(&mut |t| breaks(t))) && keep(p.bounds_of(d), args);
        separately(stands).0
    }
    pub(crate) fn news(&self, changed: &[Read], on: impl Fn(&[Read]) -> Vec<Asking>) -> Vec<Read> {
        let mut seen: FxHashSet<Asking> = FxHashSet::default();
        let mut open: FxHashMap<Read, (Asking, Reads, Answer)> = FxHashMap::default();
        let (mut front, mut work) = (changed.to_vec(), vec![]);
        while !front.is_empty() {
            let touched: Vec<Asking> = on(&front).into_iter().filter(|a| seen.insert(*a)).collect();
            front.clear();
            for of in touched {
                let Some((number, (answer, reads))) = self.shared.notes.take(&of) else { continue };
                open.insert(number, (of, reads, answer));
                front.push(number);
            }
            work.extend_from_slice(&front);
        }
        let mut differ: FxHashSet<Read> = changed.iter().copied().collect();
        while let Some(number) = work.pop() {
            let Some((_, reads, _)) = open.get(&number) else { continue };
            let below = reads.iter().filter(|r| **r != number && open.contains_key(r)).copied();
            let before = work.len();
            work.push(number);
            work.extend(below);
            if work.len() > before + 1 {
                continue;
            }
            work.pop();
            let (of, reads, answer) = open.remove(&number).unwrap();
            if of.0 {
                differ.insert(number);
            } else if !reads.iter().any(|r| differ.contains(r)) {
                self.shared.notes.put(of, (answer, reads));
            } else if !self.can_be_asked(of.1, changed) || self.ask(of.1) != answer {
                differ.insert(number);
            }
        }
        changed.iter().for_each(|r| _ = differ.remove(r));
        differ.into_iter().collect()
    }
}
