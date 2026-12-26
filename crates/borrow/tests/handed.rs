mod common;

use dream_base::Diag;
use dream_thir::{DefId, DefKind};

struct Cell {
    name: &'static str,
    ty: &'static str,
    new: &'static str,
    put: &'static str,
    is_copied: bool,
}
struct Shape {
    name: &'static str,
    ty: &'static str,
    new: &'static str,
    put: &'static str,
    is_copied: bool,
}
struct Way {
    name: &'static str,
    generics: &'static str,
    mode: &'static str,
    ty: &'static str,
    body: &'static str,
    given: &'static str,
    makes: bool,
}

const CELLS: [Cell; 4] = [
    Cell { name: "ref", ty: "Ref<S>", new: "Ref.new(S { v: \"x\" })", put: "x.v = v", is_copied: true },
    Cell { name: "helper", ty: "Ref<S>", new: "Ref.new(S { v: \"x\" })", put: "keep(x, v)", is_copied: true },
    Cell { name: "cells", ty: "Cells<S>", new: "Cells.new(1, S { v: \"x\" })", put: "x.at(0).v = v", is_copied: true },
    Cell { name: "channel", ty: "Channel<str>", new: "Channel.new(4)", put: "x.send(v) else {}", is_copied: false },
];
const SHAPES: [Shape; 9] = [
    Shape { name: "alone", ty: "C", new: "new()", put: "let x = g; PUT", is_copied: false },
    Shape { name: "slice", ty: "[C]", new: "slice()", put: "let x = g[0]; PUT", is_copied: true },
    Shape { name: "part", ty: "Part", new: "Part { c: new(), n: 1 }", put: "let x = g.c; PUT", is_copied: false },
    Shape { name: "parts", ty: "Parts", new: "Parts { c: slice(), n: 1 }", put: "let x = g.c[0]; PUT", is_copied: true },
    Shape { name: "option", ty: "Option<C>", new: "Some(new())", put: "if g is Some(x) { PUT }", is_copied: false },
    Shape { name: "options", ty: "Option<[C]>", new: "Some(slice())", put: "if g is Some(a) { let x = a[0]; PUT }", is_copied: true },
    Shape { name: "two", ty: "Two", new: "Two { c: new(), d: slice() }", put: "let x = g.d[0]; PUT", is_copied: false },
    Shape { name: "tuple", ty: "(C, usize)", new: "(new(), 1usize)", put: "let x = g.0; PUT", is_copied: false },
    Shape { name: "within", ty: "Cells<Option<[C]>>", new: "Cells.new(1, Some(slice()))", put: "if g.at(0).get() is Some(a) { let x = a[0]; PUT }", is_copied: true },
];
const fn way(name: &'static str, mode: &'static str, ty: &'static str, body: &'static str, given: &'static str) -> Way {
    Way { name, generics: "", mode, ty, body, given, makes: true }
}
const WAYS: [Way; 26] = [
    way("plain", "", "(fn() -> W)", "let g = f(); PUT", "|| G"),
    way("changing", "mut ", "(fn() -> W)", "let g = f(); PUT", "mut || G"),
    way("moved", "move ", "(move fn() -> W needs Alloc)", "let g = f(); PUT", "move || G"),
    way("owned", "", "(move fn() -> W needs Alloc)", "let g = f(); PUT", "move || G"),
    Way { makes: false, ..way("seen", "", "(fn() -> view W)", "let g = f(); PUT", "|| G") },
    way("asked", "", "(fn(usize) -> W)", "let g = f(1); PUT", "|_| G"),
    way("failing", "", "(fn() -> W fails Bad)", "let g = f() catch { _ => { return } }; PUT", "|| G"),
    way("option", "", "(move fn() -> W needs Alloc)?", "if f is Some(h) { let g = h(); PUT }", "Some(move || G)"),
    way("tuple", "", "((move fn() -> W needs Alloc), usize)", "let g = (f.0)(); PUT", "(move || G, 1)"),
    way("alias", "move ", "Makes", "let g = f(); PUT", "move || G"),
    way("nested", "", "(fn() -> (move fn() -> W needs Alloc))", "let g = f()(); PUT", "|| (move || G)"),
    way("iterated", "mut ", "(fn() -> Iter<W>)", "for g in f() { PUT }", "mut || once(G)"),
    way("slot", "mut ", "(fn(mut Option<W>))", "var a: Option<W> = None; f(mut a); if a is Some(g) { PUT }", "mut |mut a| { a = Some(G) }"),
    way("told", "", "(fn() -> usize fails Got)", "f() catch { Has(g) => { PUT; 0 } }", "|| fail Got.Has(G)"),
    way("later", "", "(fn() -> W)", "defer { let g = f(); PUT }", "|| G"),
    way("inside", "", "(fn() -> W)", "let h = || { let g = f(); PUT }; h()", "|| G"),
    way("field", "", "Mk", "let g = (f.make)(); PUT", "Mk { make: move || G }"),
    way("field_moved", "move ", "Mk", "let g = (f.make)(); PUT", "Mk { make: move || G }"),
    way("fields", "", "Mks", "let g = (f.m.make)(); PUT", "Mks { m: Mk { make: move || G }, n: 1 }"),
    way("own_method", "", "Mk", "let g = f.go(); PUT", "Mk { make: move || G }"),
    Way { generics: "<F: move fn() -> W needs Alloc>", ..way("bound_callback", "", "Own<F>", "let g = (f.make)(); PUT", "Own { make: move || G }") },
    Way { generics: "<X: Gives>", makes: false, ..way("bound", "", "X", "let g = f.give(); PUT", "Has { g: G }") },
    Way { generics: "<X: Gives>", ..way("bound_field", "", "X", "let g = f.give(); PUT", "Mk { make: move || G }") },
    Way { makes: false, ..way("any", "", "any Gives", "let g = f.give(); PUT", "Has { g: G }") },
    way("any_field", "", "any Gives", "let g = f.give(); PUT", "Mk { make: move || G }"),
    Way { makes: false, ..way("boxed", "", "Box<any Gives>", "let g = f.give(); PUT", "Box.new(Has { g: G })") },
];

const HEAD: &str = "use std.alloc.Arena
use std.box.Box
use std.refs.{Cells, Ref}
use std.task.Channel

struct S { v: str }
struct Part { c: C, n: usize }
struct Parts { c: [C], n: usize }
struct Two { c: C, d: [C] }
enum Bad { Off }
enum Got { Has(W) }
type Makes = move fn() -> W needs Alloc
struct Mk { make: move fn() -> W needs Alloc }
struct Mks { m: Mk, n: usize }
struct Own<F> { make: F }
struct Has { g: W }
trait Gives {
    fn give(self) -> W from (self, Alloc)
        needs Alloc
}
impl Gives for Has {
    fn give(self) -> W
        needs Alloc
    {
        self.g
    }
}
impl Gives for Mk {
    fn give(self) -> W
        needs Alloc
    {
        (self.make)()
    }
}
impl Mk {
    fn go(self) -> W from (self, Alloc)
        needs Alloc
    {
        (self.make)()
    }
}
fn keep(to: Ref<S> from v, v: str) { to.v = v }
fn text() -> String
    needs Alloc
{
    \"a text\".to_string()
}
fn new() -> C
    needs Alloc
{
    NEW
}
fn slice() -> [C]
    needs Alloc
{
    var all: Vec<C> = []
    all.push(new())
    all.leak()
}
fn once(g: W) -> Iter<W> from g { yield g }
";

fn word(text: &str, from: &str, to: &str) -> String {
    let is_part = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find(from) {
        let is_word = !is_part(rest[..at].chars().next_back().or(out.chars().next_back())) && !is_part(rest[at + from.len()..].chars().next());
        out.push_str(&rest[..at]);
        out.push_str(if is_word { to } else { from });
        rest = &rest[at + from.len()..];
    }
    out + rest
}

fn module(cell: &Cell, shape: &Shape) -> String {
    let put = shape.put.replace("PUT", cell.put);
    let mut out = HEAD.to_string();
    for w in &WAYS {
        let (name, generics, mode, ty) = (w.name, w.generics, w.mode, w.ty);
        let body = w.body.replace("PUT", &put);
        out += &format!("fn {name}{generics}({mode}f: {ty} from (v, Alloc), v: str) needs Alloc, Io {{ {body} }}\n");
        out += &format!("fn e0505_{name}{generics}({mode}f: {ty}, v: str) needs Alloc, Io {{ {body} }}\n");
        out += &format!("fn on_{name}{generics}({mode}f: {ty} from (v, Alloc), v: str) needs Alloc, Io {{ {name}({mode}f, v) }}\n");
        out += &format!("fn e0505_on_{name}{generics}({mode}f: {ty}, v: str) needs Alloc, Io {{ {name}({mode}f, v) }}\n");
        let lent = word(w.given, "G", "g");
        for on in ["", "on_"] {
            out += &format!("fn e0520_{on}{name}() needs Alloc, Io {{ let g = MADE; let own = text(); {on}{name}({lent}, own[..]) }}\n");
            out += &format!("fn e0520_arena_{on}{name}() needs Alloc, Io {{ let g = MADE; provide Alloc = Arena.new(1000); {on}{name}({lent}, text().leak()) }}\n");
            out += &format!("fn lives_{on}{name}() needs Alloc, Io {{ let g = MADE; {on}{name}({lent}, \"text\") }}\n");
            if w.makes {
                let made = word(w.given, "G", "MADE");
                out += &format!("fn made_{on}{name}() needs Alloc, Io {{ let own = text(); {on}{name}({made}, own[..]) }}\n");
            }
        }
    }
    let out = word(&out, "MADE", shape.new);
    let out = word(&word(&out, "W", shape.ty), "NEW", cell.new);
    word(&out, "C", cell.ty)
}

fn is_refused_though_right(module: &str, name: &str) -> bool {
    let (cell, shape) = module.split_once('_').unwrap_or_default();
    let is_given_by_a_method = ["own_method", "bound", "bound_field", "any", "any_field", "boxed"].contains(&name);
    let is_kept_with_an_alloc = name.strip_prefix("lives_").map(|n| n.trim_start_matches("on_")).is_some_and(|n| WAYS.iter().any(|w| w.name == n && (w.ty.contains("needs Alloc") || w.ty.starts_with("M") || n.ends_with("_field"))));
    match cell {
        "channel" => is_kept_with_an_alloc || shape == "within" && ["made_slot", "made_on_slot"].contains(&name),
        "ref" | "helper" => is_given_by_a_method && ["slice", "parts", "options", "two", "within"].contains(&shape),
        _ => false,
    }
}

#[test]
fn what_a_call_hands_out_lives_as_long_as_what_is_put_in() {
    let mut texts = vec![];
    for cell in &CELLS {
        for shape in SHAPES.iter().filter(|s| cell.is_copied || s.is_copied) {
            texts.push((format!("{}_{}", cell.name, shape.name), module(cell, shape)));
        }
    }
    let many = texts.len();
    let (p, sources, diags, _) = common::compile_texts(texts);
    let user_from = sources.files[sources.files.len() - many].base;
    let show = |d: &Diag| d.render(&sources, false);
    let ours: Vec<String> = diags.iter().filter(|d| d.is_error() && d.span.lo >= user_from).map(show).collect();
    assert!(ours.is_empty(), "{} not accepted by the front end\n\n{}", ours.len(), ours[..ours.len().min(8)].join("\n"));
    let found = dream_borrow::check(&p);
    let mut fns: Vec<DefId> = p.defs.iter_enumerated().filter(|(id, d)| d.span.lo >= user_from && d.kind == DefKind::Fn && p.body(*id).is_some()).map(|x| x.0).collect();
    fns.sort_by_key(|f| p.defs[*f].span.lo);
    let mut codes = vec![vec![]; fns.len()];
    for d in found.iter().filter(|d| d.is_error() && d.span.lo >= user_from) {
        codes[fns.partition_point(|f| p.defs[*f].span.lo <= d.span.lo) - 1].push(d);
    }
    let (mut refused, mut accepted, mut failures) = (0, 0, vec![]);
    for (f, mine) in fns.iter().zip(&codes) {
        let name = p.defs[*f].name.as_str();
        let file = sources.file_of(p.defs[*f].span.lo).map(|f| sources.file(f).module.clone()).unwrap_or_default();
        let is_wrong = name.starts_with("e05");
        *(if is_wrong { &mut refused } else { &mut accepted }) += 1;
        if (is_wrong || is_refused_though_right(&file, name)) == mine.is_empty() {
            failures.push(format!("{file}.{name}: {}", mine.first().map_or("accepted".to_string(), |d| show(d))));
        }
    }
    assert!(failures.is_empty(), "{} of {refused} wrong and {accepted} right ones\n\n{}", failures.len(), failures.join("\n"));
}
