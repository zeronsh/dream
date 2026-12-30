use crate::outline::Likeness;
use dream_ast::{Ast, ItemId, Sheet, TokenRange};
use dream_base::par::par_map;
use dream_base::source::TEXTS;
use dream_base::{FileId, FxHashMap, Move, SourceFile, SourceMap, Span, Symbol};
use dream_expand::{Known, Written};
use dream_sema::{Shape, Unit, Was};

pub struct Asked<'a> {
    pub asts: &'a mut [Sheet],
    pub first_file: usize,
    pub first_piece: usize,
    pub before: &'a SourceMap,
    pub sources: &'a SourceMap,
    pub names: &'a Known,
    pub written: Option<&'a Written>,
    pub shape: &'a Shape,
    pub is_changed: &'a dyn Fn(usize) -> bool,
    pub next: u32,
    pub known: usize,
}

struct ReadAgain {
    sheet: Sheet,
    known: Option<usize>,
    base: u32,
}

struct Answer {
    sheet: usize,
    tokens: TokenRange,
    by: Symbol,
    maker: u32,
}
type Answers = FxHashMap<(u32, u32), Vec<Answer>>;

#[derive(Default)]
struct Alive {
    extents: FxHashMap<usize, Vec<(u32, u32)>>,
    unless_made_again: FxHashMap<usize, Vec<(u32, u32)>>,
}
fn lies_in(extents: &FxHashMap<usize, Vec<(u32, u32)>>, sheet: usize, site: Span) -> bool {
    extents.get(&sheet).is_some_and(|e| e.iter().any(|e| e.0 <= site.lo && site.hi <= e.1))
}

fn whole_extent(a: &Ast, item: ItemId) -> Option<Span> {
    let tokens = &a.tokens[a.items[item].tokens.range()];
    Some(Span::new(tokens.first()?.lo, tokens.last()?.hi))
}

impl Asked<'_> {
    pub fn is_answered_alike(self) -> bool {
        let Some(read) = self.read_again() else { return false };
        let taken: Vec<(usize, usize)> = (0..self.first_file).map(|i| (i, i)).chain(read.iter().enumerate().filter_map(|(i, r)| Some((r.known?, self.first_file + i)))).collect();
        let is_anew: Vec<bool> = read.iter().map(|r| r.known.is_none()).collect();
        let written = self.written.filter(|_| taken.iter().all(|(from, to)| from == to));
        let mut sources = self.sources.clone();
        sources.moves.retain(|m| m.from < self.next);
        sources.moves.extend(read.iter().zip(&self.sources.files[self.first_file..]).filter(|(r, _)| r.known.is_none()).map(|(r, f)| Move { from: r.base, to: f.base }));
        let mut asts: Vec<Sheet> = std::iter::repeat_with(Sheet::default).take(self.first_file).chain(read.into_iter().map(|r| r.sheet)).collect();
        taken.iter().for_each(|(from, to)| std::mem::swap(&mut self.asts[*from], &mut asts[*to]));
        let expanded = dream_expand::expand_what_changed(&mut asts, &mut sources, self.names, written.map(|w| (w, &is_anew[..])), Default::default());
        taken.iter().for_each(|(from, to)| std::mem::swap(&mut self.asts[*from], &mut asts[*to]));
        expanded.diags.is_empty() && self.are_answers_alike(&asts, &sources)
    }

    fn are_answers_alike(&self, asts: &[Sheet], sources: &SourceMap) -> bool {
        let made = self.sources.made.len();
        let old = |i: usize| if i < self.known { self.sheet_in_the_state(i) } else { self.sheet_of_a_piece(i) };
        let new = |i: usize| self.file_of(sources, i);
        let Some(after) = self.answers(asts, sources, made..sources.made.len(), &new, None) else { return false };
        let mut likeness: FxHashMap<(usize, usize), Likeness> = FxHashMap::default();
        let mut is_alike = |(a, b): (&Answer, &Answer)| {
            let of_files = likeness.entry((a.sheet, b.sheet)).or_insert_with(|| Likeness::new(&self.asts[a.sheet], &asts[b.sheet], sources));
            (a.by, a.maker) == (b.by, b.maker) && of_files.of(a.tokens, b.tokens)
        };
        [false, true].into_iter().all(|takes_new| {
            let Some(before) = self.answers(self.asts, sources, 0..made, &old, Some(&self.alive(sources, takes_new))) else { return false };
            before.len() == after.len() && after.iter().all(|(site, after)| before.get(site).is_some_and(|before| before.len() == after.len() && before.iter().zip(after).all(&mut is_alike)))
        })
    }

    fn read_again(&self) -> Option<Vec<ReadAgain>> {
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
        let read = |i: usize| {
            let ((number, known, base), f) = (places[i], &files[i]);
            if known.is_some() {
                return Some(ReadAgain { sheet: Sheet::default(), known, base });
            }
            let source = SourceFile { path: f.path.clone(), module: f.module.clone(), text: f.text.clone(), base };
            let (ast, diags) = dream_parse::parse_file(FileId(number), &source);
            diags.is_empty().then(|| ReadAgain { sheet: ast.into(), known, base })
        };
        par_map(files.len(), 1, read).into_iter().collect()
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

    fn alive(&self, sources: &SourceMap, takes_new: bool) -> Alive {
        let mut out = Alive::default();
        let is_written = |ast: usize, item: ItemId| self.asts[ast].items[item].tokens.end as usize <= self.asts[ast].written;
        let mut add = |u: &Unit| {
            let (ast, item) = if let (Was::Same(ast, item), false) = (u.was, takes_new) { (ast, item) } else { (u.ast, u.item) };
            if let Some(at) = whole_extent(&self.asts[ast], item) {
                let at = sources.called(at);
                let to = if ast < self.first_piece && !is_written(ast, item) { &mut out.unless_made_again } else { &mut out.extents };
                to.entry(ast).or_default().push((at.lo, at.hi));
            }
        };
        for u in self.shape.iter().flatten().flatten() {
            if u.members.is_empty() || !is_written(u.ast, u.item) { add(u) } else { u.members.iter().for_each(&mut add) }
        }
        out
    }

    fn answers(&self, asts: &[Sheet], sources: &SourceMap, of: std::ops::Range<usize>, sheet_of: &dyn Fn(usize) -> Option<usize>, alive: Option<&Alive>) -> Option<Answers> {
        let mut out = Answers::default();
        let mut taken: FxHashMap<usize, usize> = FxHashMap::default();
        let mut unless_made_again: Vec<((u32, u32), Answer)> = vec![];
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
            let is_of_the_state = sheet < self.first_piece;
            let is_whole = is_of_the_state && self.shape.get(sheet - self.first_file).is_some_and(Option::is_none);
            let counts = alive.is_none_or(|a| is_whole || lies_in(&a.extents, sheet, site));
            if !counts && !alive.is_some_and(|a| lies_in(&a.unless_made_again, sheet, site)) {
                continue;
            }
            let at = sources.settled_span(site);
            let answer = Answer { sheet, tokens, by: f.by, maker: sources.settled(f.maker) };
            if counts { out.entry((at.lo, at.hi)).or_default().push(answer) } else { unless_made_again.push(((at.lo, at.hi), answer)) }
        }
        let mut kept = Answers::default();
        unless_made_again.into_iter().filter(|(at, _)| !out.contains_key(at)).for_each(|(at, a)| kept.entry(at).or_default().push(a));
        out.extend(kept);
        let is_whole = |(sheet, end): (&usize, &usize)| *end == asts[*sheet].tokens.len();
        taken.iter().all(is_whole).then_some(out)
    }
}

