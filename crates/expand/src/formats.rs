use crate::eval::{Ctl, Evaluator, Limits, R, STACK_SIZE};
use crate::quote::input;
use crate::value::*;
use crate::world::{ItemRef, ModId, World};
use crate::Known;
use dream_ast::{FnFlavor, ItemKind, Sheet, Token, TokenKind};
use dream_base::alloc::on_a_heap_used_again;
use dream_base::source::MADE;
use dream_base::{SourceMap, Span, Symbol};
use dream_parse::lexer::lex_inside_a_macro;
use std::cell::{Cell, RefCell};
use std::ops::Range;
use std::rc::Rc;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

const STEPS: i64 = 8_000_000;
const STEPS_FOR_A_TOKEN: i64 = 4_000;
const MEMORY: i64 = 1 << 26;
const NESTED: usize = 3;
const ROOM_AROUND: usize = 16;

pub type Piece<'a> = dyn Fn(&str, usize, usize) -> String + 'a;

pub struct Written<'a> {
    base: u32,
    text: &'a str,
    tokens: Rc<TokenText>,
    free: Vec<Range<usize>>,
    piece: &'a Piece<'a>,
}

fn lo(t: &Token) -> u32 {
    t.lo - (t.kind == TokenKind::FmtSpec) as u32
}

impl<'a> Written<'a> {
    pub fn holds(&self, at: Span) -> bool {
        at.lo >= self.base && at.hi as usize <= self.base as usize + self.text.len()
    }
    pub fn text(&self, at: Span) -> &'a str {
        &self.text[(at.lo - self.base) as usize..(at.hi - self.base) as usize]
    }
    pub fn token(&self, t: &Token) -> &'a str {
        self.text(Span::new(lo(t), t.hi))
    }
    fn is_of(&self, t: &Tokens) -> bool {
        Rc::ptr_eq(&t.rc, &self.tokens)
    }
    fn gap(&self, t: &Tokens, index: usize) -> &'a str {
        let (tokens, at) = (&t.rc.tokens, t.lo as usize + index);
        let from = at.checked_sub(1).map_or(self.base, |i| tokens[i].hi);
        let to = tokens.get(at).map_or(self.base + self.text.len() as u32, lo);
        self.text(Span::new(from, to))
    }
    fn free(&mut self, t: &Tokens) {
        if let [a, .., b] = t.items() {
            self.free.push((lo(a) - self.base) as usize..(b.hi - self.base) as usize);
        }
    }
}

impl Evaluator<'_> {
    fn written_of(&mut self, t: &Tokens, what: &str) -> R<()> {
        match &self.written {
            None => self.trapped(format!("only a function that `@format(..)` names can ask for `{what}`: a macro gives the same code whatever stands between its tokens")),
            Some(w) if !w.is_of(t) => self.trapped(format!("`{what}` is only known of tokens that stand in the body of the call")),
            Some(_) => Ok(()),
        }
    }
    pub fn gap(&mut self, t: &Tokens, index: usize) -> R<Value> {
        self.written_of(t, "gap")?;
        if index > t.items().len() {
            return self.trapped(format!("there is no gap {index} beside {} tokens", t.items().len()));
        }
        let text = self.written.as_ref().unwrap().gap(t, index);
        self.burn(text.len() / 32)?;
        self.charge(text.len())?;
        Ok(Value::str(text))
    }
    pub fn spaced_freely(&mut self, t: &Tokens) -> R<Value> {
        self.written_of(t, "spaced_freely")?;
        self.written.as_mut().unwrap().free(t);
        Ok(Value::Tokens(t.clone()))
    }
    pub fn laid_out(&mut self, t: &Tokens, width: usize, indent: usize) -> R<Value> {
        self.written_of(t, "laid_out")?;
        if t.items().is_empty() {
            return Ok(Value::str(""));
        }
        let w = self.written.as_mut().unwrap();
        w.free(t);
        let (a, b) = (&t.items()[0], &t.items()[t.items().len() - 1]);
        let (text, piece) = (w.text(Span::new(lo(a), b.hi)), w.piece);
        self.burn(1000 + text.len() * 20)?;
        let made = piece(text, width, indent.min(1 << 10));
        self.charge(made.len())?;
        Ok(Value::str(made))
    }
}

pub struct Functions<'w> {
    world: &'w World<'w>,
    steps: Cell<i64>,
    nested: Cell<usize>,
    given_up: RefCell<Vec<ItemRef>>,
}

pub fn with_functions<T: Send>(asts: &[Sheet], sm: &SourceMap, known: &Known, jobs: usize, run: impl Fn(&Functions, usize) -> T + Sync) -> Vec<T> {
    let world = &World::new(asts, sm, &known.0);
    let next = AtomicUsize::new(0);
    let done: Vec<Mutex<Option<T>>> = (0..jobs).map(|_| Mutex::default()).collect();
    std::thread::scope(|s| {
        let worker = || {
            while let i = next.fetch_add(1, Ordering::Relaxed)
                && i < jobs
            {
                let functions = Functions { world, steps: Cell::new(0), nested: Cell::new(0), given_up: RefCell::default() };
                *done[i].lock().unwrap() = Some(run(&functions, i));
            }
        };
        let start = |_| std::thread::Builder::new().name("format".into()).stack_size(STACK_SIZE).spawn_scoped(s, move || on_a_heap_used_again(worker)).expect("a thread for the functions that lay out");
        let started: Vec<_> = (0..dream_base::par::threads().min(jobs)).map(start).collect();
        started.into_iter().for_each(|t| t.join().unwrap_or_else(|why| std::panic::resume_unwind(why)));
    });
    done.into_iter().map(|d| d.into_inner().unwrap().unwrap()).collect()
}

impl Functions<'_> {
    pub fn lay_out(&self, module: &str, name: Symbol, body: &str, width: usize, piece: &Piece) -> Result<(String, Vec<Range<usize>>), String> {
        let world = self.world;
        let r = world.module_named(module).and_then(|m| world.module(m).items.get(&name).copied()).ok_or_else(|| format!("there is no function `{name}` in `{module}`"))?;
        if !matches!(world.item(r).kind, ItemKind::Fn(f) if f.flavor == FnFlavor::Comptime && f.params.len() == 2) {
            return Err(format!("`{name}` is no `comptime fn {name}(input: Tokens, width: usize) -> String`"));
        }
        if self.given_up.borrow().contains(&r) {
            return Err(format!("`{name}` ran too long at a call before this one"));
        }
        if self.nested.get() == NESTED {
            return Err(format!("calls that are laid out by a function stand in each other more than {NESTED} deep"));
        }
        let room = (MADE - world.sm.end_of_texts()) as usize;
        if body.len() + MEMORY as usize + ROOM_AROUND > room {
            return Err("its body is too large".into());
        }
        let base = MADE - (body.len() + ROOM_AROUND) as u32;
        let read = lex_inside_a_macro(body, base).ok_or("its text cannot be read")?;
        let end = Span::new(base + body.len() as u32, base + body.len() as u32);
        if self.nested.get() == 0 {
            self.steps.set(STEPS + STEPS_FOR_A_TOKEN * read.tokens.len() as i64);
        }
        let mut ev = Evaluator::new(world);
        ev.begin(&Limits { fuel: self.steps.get(), memory: MEMORY }, 0, ModId(r.file), world.item(r).name.span);
        let tokens = input(&read.tokens, read.range, end);
        ev.written = Some(Written { base, text: body, tokens: tokens.rc.clone(), free: vec![], piece });
        self.nested.update(|n| n + 1);
        let f = ev.function(r);
        let given = vec![Value::Tokens(tokens), Value::usize(width)];
        let made = ev.call(&f, given).and_then(|v| ev.unwrapped(v));
        self.nested.update(|n| n - 1);
        self.steps.update(|left| left.min(ev.fuel));
        let free = ev.written.take().map(|w| w.free).unwrap_or_default();
        match made {
            Ok(Value::Str(s)) => Ok((s.as_str().to_owned(), free)),
            Ok(v) => Err(format!("`{name}` gives {} and no text", v.describe())),
            Err(c) => {
                if ev.is_exhausted() || ev.memory < 0 {
                    self.given_up.borrow_mut().push(r);
                    return Err(format!("`{name}` takes too {}", if ev.is_exhausted() { "many steps" } else { "much memory" }));
                }
                if c == Ctl::Later {
                    return Err(format!("`{name}` asks for something that is only there while a program is compiled, such as a file"));
                }
                Err(ev.problem(c, &format!("`{name}`"), Span::NONE).msg)
            }
        }
    }
}
