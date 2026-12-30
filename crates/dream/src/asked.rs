use crate::outline::Likeness;
use dream_ast::{Ast, ItemId, Sheet, TokenRange};
use dream_base::par::par_map;
use dream_base::source::TEXTS;
use dream_base::{FileId, FxHashMap, FxHashSet, Move, SourceFile, SourceMap, Span, Symbol};
use dream_expand::Known;
use dream_sema::{Shape, Unit};

pub struct Asked<'a> {
    pub asts: &'a [Sheet],
    pub first_file: usize,
    pub first_piece: usize,
    pub before: &'a SourceMap,
    pub sources: &'a SourceMap,
    pub names: &'a Known,
    pub shape: &'a Shape,
    pub is_changed: &'a dyn Fn(usize) -> bool,
    pub next: u32,
    pub known: usize,
}

struct Answer {
    sheet: usize,
    tokens: TokenRange,
    by: Symbol,
    maker: u32,
}
type Answers = FxHashMap<(u32, u32), Vec<Answer>>;

fn whole_extent(a: &Ast, item: ItemId) -> Option<Span> {
    let tokens = &a.tokens[a.items[item].tokens.range()];
    Some(Span::new(tokens.first()?.lo, tokens.last()?.hi))
}

impl Asked<'_> {
    pub fn is_answered_alike(&self) -> bool {
        let Some((asts, sources)) = self.asked_again() else { return false };
        let made = self.sources.made.len();
        let old = |i: usize| if i < self.known { self.sheet_in_the_state(i) } else { self.sheet_of_a_piece(i) };
        let Some(before) = self.answers(self.asts, &sources, 0..made, &old, Some(&self.alive(&sources))) else { return false };
        let new = |i: usize| self.file_of(&sources, i);
        let Some(after) = self.answers(&asts, &sources, made..sources.made.len(), &new, None) else { return false };
        before.len() == after.len() && after.iter().all(|(site, after)| before.get(site).is_some_and(|before| self.are_alike(&asts, &sources, before, after)))
    }

    fn are_alike(&self, asts: &[Sheet], sources: &SourceMap, before: &[Answer], after: &[Answer]) -> bool {
        let is_alike = |(a, b): (&Answer, &Answer)| {
            (a.by, a.maker) == (b.by, b.maker) && Likeness::new(&self.asts[a.sheet], &asts[b.sheet], sources).of(a.tokens, b.tokens)
        };
        before.len() == after.len() && before.iter().zip(after).all(is_alike)
    }

    fn asked_again(&self) -> Option<(Vec<Sheet>, SourceMap)> {
        let mut sources = self.sources.clone();
        let files = &self.sources.files[self.first_file..];
        let sheets: FxHashMap<u32, usize> = (self.first_file..self.first_piece).map(|i| (self.asts[i].file.0.0, i)).collect();
        let mut next = self.next;
        let mut places = vec![];
        for (i, f) in files.iter().enumerate() {
            let number = (self.first_file + i) as u32;
            let known = sheets.get(&number).copied().filter(|s| self.asts[*s].sites.is_empty() && !(self.is_changed)(*s));
            places.push((number, known, next));
            if known.is_none() {
                next = next.checked_add(f.text.len() as u32 + 1).filter(|n| *n < TEXTS)?;
            }
        }
        let read = par_map(files.len(), 1, |i| {
            let (number, known, base) = places[i];
            if let Some(s) = known {
                return Some(self.asts[s].clone());
            }
            let f = &files[i];
            let source = SourceFile { path: f.path.clone(), module: f.module.clone(), text: f.text.clone(), base };
            let (ast, diags) = dream_parse::parse_file(FileId(number), &source);
            diags.is_empty().then(|| ast.into())
        });
        let mut asts = self.asts[..self.first_file].to_vec();
        for sheet in read {
            asts.push(sheet?);
        }
        sources.moves.retain(|m| m.from < self.next);
        for (i, (_, known, base)) in places.iter().enumerate() {
            if known.is_none() {
                sources.moves.push(Move { from: *base, to: files[i].base });
            }
        }
        let expanded = dream_expand::expand_with(&mut asts, &mut sources, self.names, Default::default());
        expanded.diags.is_empty().then_some((asts, sources))
    }

    fn sheet_in_the_state(&self, i: usize) -> Option<usize> {
        let site = self.sources.called(self.sources.made[i].site);
        self.before.file_of(site.lo).map(|f| f.0 as usize)
    }
    fn sheet_of_a_piece(&self, i: usize) -> Option<usize> {
        let file = self.file_of(self.sources, i)?;
        (self.first_piece..self.asts.len()).find(|s| self.asts[*s].file.0.0 as usize == file)
    }
    fn file_of(&self, sources: &SourceMap, i: usize) -> Option<usize> {
        sources.file_of(sources.called(sources.made[i].site).lo).map(|f| f.0 as usize)
    }

    fn alive(&self, sources: &SourceMap) -> FxHashSet<(usize, u32, u32)> {
        let mut out = FxHashSet::default();
        let mut add = |u: &Unit| {
            let a = &self.asts[u.ast];
            if let Some(at) = whole_extent(a, u.item) {
                let at = sources.called(at);
                out.insert((u.ast, at.lo, at.hi));
            }
        };
        for u in self.shape.iter().flatten().flatten() {
            let is_written = self.asts[u.ast].items[u.item].tokens.end as usize <= self.asts[u.ast].written;
            if u.members.is_empty() || !is_written { add(u) } else { u.members.iter().for_each(&mut add) }
        }
        out
    }

    fn answers(&self, asts: &[Sheet], sources: &SourceMap, of: std::ops::Range<usize>, sheet_of: &dyn Fn(usize) -> Option<usize>, alive: Option<&FxHashSet<(usize, u32, u32)>>) -> Option<Answers> {
        let mut out = Answers::default();
        let mut taken: FxHashMap<usize, usize> = FxHashMap::default();
        let mut extents: FxHashMap<usize, Vec<(u32, u32)>> = FxHashMap::default();
        alive.into_iter().flatten().for_each(|(s, lo, hi)| extents.entry(*s).or_default().push((*lo, *hi)));
        for i in of {
            let sheet = sheet_of(i)?;
            if sheet < self.first_file {
                continue;
            }
            let f = &sources.made[i];
            let a = &asts[sheet];
            let start = taken.entry(sheet).or_insert(a.written);
            let tokens = TokenRange { start: *start as u32, end: (*start + f.tokens.len()) as u32 };
            *start = tokens.end as usize;
            if *start > a.tokens.len() {
                return None;
            }
            let site = sources.called(f.site);
            let is_whole = alive.is_none() || sheet < self.first_piece && self.shape.get(sheet - self.first_file).is_some_and(Option::is_none);
            if !is_whole && !extents.get(&sheet).is_some_and(|e| e.iter().any(|e| e.0 <= site.lo && site.hi <= e.1)) {
                continue;
            }
            let at = sources.settled_span(site);
            out.entry((at.lo, at.hi)).or_default().push(Answer { sheet, tokens, by: f.by, maker: sources.settled(f.maker) });
        }
        let is_whole = |(sheet, end): (&usize, &usize)| *end == asts[*sheet].tokens.len();
        taken.iter().all(is_whole).then_some(out)
    }
}

