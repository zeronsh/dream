import collections, concurrent.futures as cf, os, pathlib, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
OLD = os.environ.get('OLD')
D = pathlib.Path(tempfile.gettempdir()) / 'where_two_meet'
HEAD = '''use std.alloc.Heap
use std.refs.Ref
struct P { t: String }
fn made(t: str, n: u64) -> String needs Alloc { "<{t} {n}>" }
fn mk(y: str) -> Vec<String> needs Alloc { [made(y, 1), made(y, 2)] }
'''
VIEWS = {'WRONG': ['l[0][..]', 'l[1][1..]', 'if l[0].len > 2 { l[1][..] } else { y }'], 'right': ['y', 'if l[0].len > 2 { y } else { "k" }', '{ let k = l[0][..]; if k.len > 2 { y } else { "k" } }']}
BODIES = {'WRONG': ['b[..]', 'if b.len > 2 { b[1..] } else { y }', '{ let k = b[..]; k }'], 'right': ['y', 'if b.len > 2 { y } else { "k" }', '{ let k = b[..]; if k.len > 2 { y } else { "k" } }']}
HELD = {'inline': ('', '|b: view String| BODY'), 'let': ('let c = |b: view String| BODY; ', 'c'), 'let move': ('let c = move |b: view String| BODY; ', 'c'), 'typed': ('let c: move fn(view String) -> str = move |b| BODY; ', 'c'), 'typed ()': ('let c: move fn(view String) -> str from () = move |b| BODY; ', 'c'), 'from b': ('let c: move fn(b: view String) -> str from b = move |b| BODY; ', 'c')}

GIVE = '''trait Give { type View; fn view(self) -> Self.View }
struct H { s: str }
impl Give for H { type View = str; fn view(self) -> str { self.s } }
struct Two { a: str, b: str }
impl Give for Two { type View = (str, str); fn view(self) -> (str, str) { (self.a, self.b) } }
struct May { s: str }
impl Give for May { type View = Option<str>; fn view(self) -> Option<str> { Some(self.s) } }
struct Seen { s: str }
struct In { s: str }
impl Give for In { type View = Seen; fn view(self) -> Seen { Seen { s: self.s } } }
'''
MAKE = '''trait Make { type Out; fn out(self, l: [String], y: str) -> Self.Out needs Alloc }
struct M {}
'''
SAYS = '''trait Says { fn say(self) -> str from self; fn set(mut self from s, s: str) }
struct A { s: str }
impl Says for A { fn say(self) -> str from self { self.s } fn set(mut self from s, s: str) { self.s = s } }
struct Room { one: any Says }
'''
TRAITS = [
    ('view of a struct', GIVE, 'let h = H { s: S }; let v = h.view(); v'),
    ('generic view', GIVE + 'fn via<T: Give>(t: T) -> T.View { t.view() }\n', 'via(H { s: S })'),
    ('view kept', GIVE + 'struct Keep<T: Give> { v: T.View }\nfn keep<T: Give>(t: T) -> Keep<T> { Keep { v: t.view() } }\n', '{ let k = keep(H { s: S }); k.v }'),
    ('pair', GIVE + 'fn via<T: Give>(t: T) -> T.View { t.view() }\n', '{ let (a, b) = via(Two { a: y, b: S }); b }'),
    ('option', GIVE + 'fn via<T: Give>(t: T) -> T.View { t.view() }\n', 'via(May { s: S }) else { "" }'),
    ('struct in it', GIVE + 'fn via<T: Give>(t: T) -> T.View { t.view() }\n', 'via(In { s: S }).s'),
    ('list of views', GIVE + 'fn all<T: Give>(ts: [T]) -> Vec<T.View> needs Alloc { var o: Vec<T.View> = []; for t in ts { o.push(t.view()) }; o }\n', 'all([H { s: y }, H { s: S }])[1]'),
    ('given a list', MAKE + 'impl Make for M { type Out = str; fn out(self, l: [String], y: str) -> str needs Alloc { S } }\nfn run<X: Make>(x: X, l: [String], y: str) -> X.Out needs Alloc { x.out(l, y) }\n', 'run(M {}, l, y)'),
    ('given a list direct', MAKE + 'impl Make for M { type Out = str; fn out(self, l: [String], y: str) -> str needs Alloc { S } }\n', 'M {}.out(l, y)'),
    ('own list', MAKE + 'impl Make for M { type Out = str; fn out(self, q: [String], y: str) -> str needs Alloc { let l = mk(y); S } }\nfn run<X: Make>(x: X, l: [String], y: str) -> X.Out needs Alloc { x.out(l, y) }\n', 'run(M {}, l, y)'),
    ('own list from', MAKE.replace('-> Self.Out needs', '-> Self.Out from y needs') + 'impl Make for M { type Out = str; fn out(self, l: [String], y: str) -> str from y needs Alloc { S } }\nfn run<X: Make>(x: X, l: [String], y: str) -> X.Out from y needs Alloc { x.out(l, y) }\n', 'run(M {}, l, y)'),
    ('callback of a trait', GIVE + 'fn with<T: Give, U>(t: T, f: fn(T.View) -> U) -> U { f(t.view()) }\n', 'with(H { s: S }, |v| v)'),
    ('callback named', GIVE + 'fn with<T: Give, U>(t: T, f: fn(T.View) -> U) -> U { f(t.view()) }\n', '{ let f = |v: str| v; with(H { s: S }, f) }'),
    ('callback on its own', GIVE + 'struct Own { t: String }\nimpl Give for Own { type View = str; fn view(self) -> str { self.t } }\nfn with<T: Give, U>(t: T, f: fn(T.View) -> U) -> U { f(t.view()) }\n', '{ let o = Own { t: made(y, 5) }; with(o, |b| BODY) }'),
    ('trait callback', 'trait Run { type Of; fn run<U>(self, f: fn(view Self.Of) -> U) -> U }\nstruct R<T> { x: T }\nimpl<T> Run for R<T> { type Of = T; fn run<U>(self, f: fn(view T) -> U) -> U { f(self.x) } }\n', '{ let o = R { x: made(y, 5) }; o.run(F) }'),
    ('trait callback generic', 'trait Run { type Of; fn run<U>(self, f: fn(view Self.Of) -> U) -> U }\nstruct R<T> { x: T }\nimpl<T> Run for R<T> { type Of = T; fn run<U>(self, f: fn(view T) -> U) -> U { f(self.x) } }\nfn go<X: Run, U>(x: X, f: fn(view X.Of) -> U) -> U { x.run(f) }\n', '{ let o = R { x: made(y, 5) }; go(o, F) }'),
    ('any pushed', SAYS, ('var o: Vec<any Says> = []', 'o.push(A { s: S })', 'o[0].say()')),
    ('any set', SAYS, ('var o: any Says = A { s: y }', 'o = A { s: S }', 'o.say()')),
    ('any set by method', SAYS, ('var o: any Says = A { s: y }', 'o.set(S)', 'o.say()')),
    ('any changed by a function', SAYS + 'fn put(mut o: any Says from s, s: str) { o.set(s) }\n', ('var o: any Says = A { s: y }', 'put(mut o, S)', 'o.say()')),
    ('any in a struct', SAYS, ('var o = Room { one: A { s: y } }', 'o.one = A { s: S }', 'o.one.say()')),
    ('any in an option', SAYS, ('var o: Option<any Says> = None', 'o = Some(A { s: S })', 'if o is Some(a) { a.say() } else { "" }')),
    ('any lent', SAYS, ('var a = A { s: y }', '{ let m: mut any Says = mut a; m.set(S) }', 'a.s')),
    ('any lent in a list', SAYS, ('var a = A { s: y }', '{ var ms: Vec<mut any Says> = [mut a]; for mut m in mut ms { m.set(S) } }', 'a.s')),
    ('any returned', SAYS + 'fn boxed(s: str) -> any Says needs Alloc { A { s } }\n', ('var o: any Says = A { s: y }', 'o = boxed(S)', 'o.say()')),
    ('any of a generic', SAYS + 'fn boxed<T: Says + Clone>(t: T) -> any Says needs Alloc { t.clone() }\n@derive(Clone)\nstruct B { s: str }\nimpl Says for B { fn say(self) -> str from self { self.s } fn set(mut self from s, s: str) { self.s = s } }\n', ('var o: any Says = A { s: y }', 'o = boxed(B { s: S })', 'o.say()')),
    ('any keeps a callback', 'trait Runs { fn run(self, b: String) -> str }\nstruct C { f: move fn(view String) -> str }\nimpl Runs for C { fn run(self, b: String) -> str { (self.f)(b) } }\n', '{ let o: any Runs = C { f: move F }; let q = made(y, 5); let u = o.run(q); u }'),
    ('trait sets a view', 'trait Sets { type V; fn put(mut self from v, v: Self.V) }\nstruct Kept { s: str }\nimpl Sets for Kept { type V = str; fn put(mut self from v, v: str) { self.s = v } }\nfn go<X: Sets>(mut x: X from v, v: X.V) { x.put(v) }\n', ('var o = Kept { s: y }', 'go(mut o, S)', 'o.s')),
    ('trait sets without from', 'trait Sets { type V; fn put(mut self, v: Self.V) }\nstruct Kept { s: str }\nimpl Sets for Kept { type V = str; fn put(mut self, v: str) { self.s = v } }\nfn go<X: Sets>(mut x: X, v: X.V) { x.put(v) }\n', ('var o = Kept { s: y }', 'go(mut o, S)', 'o.s')),
    ('cell of a view', GIVE + 'struct Slot<T: Give> { c: Ref<T.View> }\nfn put<T: Give>(s: Slot<T>, t: T) where T.View: Copy { s.c.set(t.view()) }\n', ('let o: Slot<H> = Slot { c: Ref.new(y) }', 'put(o, H { s: S })', 'o.c.get()')),
    ('static table', GIVE + 'struct Row<T: Give> { f: static fn(T) -> T.View }\nfn see(h: H) -> str { h.s }\n', '{ let r: Row<H> = Row { f: see }; (r.f)(H { s: S }) }'),
]

EACH = 'fn each<T, U>(l: [T], f: fn(view T) -> U) -> Iter<U> { for x in l { yield f(x) } }\n'
KEEPS = 'fn each<T, U>(l: [T], move f: move fn(view T) -> U) -> Iter<U> { for x in l { yield f(x) } }\n'
OWNS = 'fn each<T: Clone, U>(l: [T], f: fn(view T) -> U) -> Iter<U> needs Alloc { for x in l { let c = x.clone(); yield f(c) } }\n'
TAKES = 'fn each<U>(move l: Vec<String>, f: fn(view String) -> U) -> Iter<U> { for x in l { yield f(x) } }\n'
METHOD = 'struct G<U> { f: move fn(view String) -> U }\nimpl<U> G<U> { fn each(self, l: [String]) -> Iter<U> { for x in l { yield (self.f)(x) } } }\n'
NESTED = EACH + 'fn twice<T, U>(l: [T], f: fn(view T) -> U) -> Iter<U> { for x in each(l, |q| f(q)) { yield x } }\n'
STARTS = {'each': (EACH, 'each(l, F)'), 'keeps': (KEEPS, 'each(l, move F)'), 'owns': (OWNS, 'each(l, F)'), 'takes': (TAKES, 'each(mk(y), F)'), 'takes moved': (TAKES, 'each(move l, F)'), 'method': (METHOD, 'g.each(l)'), 'nested': (NESTED, 'twice(l, F)'), 'on its own list': (EACH + 'fn own<U>(y: str, f: fn(view String) -> U) -> Iter<U> needs Alloc { let k = mk(y); for x in each(k, |q| f(q)) { yield x } }\n', 'own(y, F)'), 'of a part': (EACH, 'each(l[1..], F)')}
ENDS = {
    'last': 'I.last() else { "" }', 'loop': '{ var r = ""; for x in I { r = x }; r }', 'named': '{ let i = I; i.last() else { "" } }', 'next': '{ var i = I; i.next() else { "" } }',
    'collect': '{ let v: Vec<str> = I.collect(); v[0] }', 'map': 'I.map(|x| x).last() else { "" }', 'kept var': '{ var r = ""; var i = I; while i.next() is Some(x) { r = x }; r }',
    'first two': '{ var i = I; let a = i.next(); let b = i.next(); a else { "" } }', 'fold': 'I.fold("", |a, x| x)', 'push': '{ var v: Vec<str> = []; for x in I { v.push(x) }; v[0] }', 'filter': 'I.filter(|x| x.len > 0).last() else { "" }',
    'pairs': '{ var r = ""; for (i, x) in I { r = x }; r }', 'chain': 'I.chain(["k"].iter().map(|k| k).take(0)).last() else { "" }', 'returned': '{ let q = || I; q().last() else { "" } }',
}
FEEDS = {
    'from a list': ('fn over(l: [String], y: str) -> Iter<str> { for b in l { yield BODY } }\n', 'over(l, y)'),
    'from its own list': ('fn over(l: [String], y: str) -> Iter<str> needs Alloc { let k = mk(y); for b in k { yield BODY } }\n', 'over(l, y)'),
    'from a text of a turn': ('fn over(l: [String], y: str) -> Iter<str> needs Alloc { for x in l { let b = "{x}q".to_string(); yield BODY } }\n', 'over(l, y)'),
    'from what it was moved': ('fn over(move k: Vec<String>, y: str) -> Iter<str> { for b in k { yield BODY } }\n', 'over(mk(y), y)'),
}

LENT = '''enum E { One(String), Two { t: String, n: u64 }, No }
struct S { o: Option<String>, e: E, v: Vec<String>, p: (String, u64), k: P }
struct O { a: str, b: str }
enum W { Has(str), Two { a: str, b: str }, No }
fn s_of(y: str) -> S needs Alloc { S { o: Some(made(y, 3)), e: E.One(made(y, 4)), v: mk(y), p: (made(y, 5), 1), k: P { t: made(y, 6) } } }
fn part(s: S) -> Option<view String> { if s.o is Some(t) { Some(t) } else { None } }
fn some(mut o: Option<str>) -> Option<mut str> from o { if o is Some(mut t) { Some(mut t) } else { None } }
'''
READ = {
    'if let': 'if s.o is Some(b) { BODY } else { "" }', 'match': 'match s.o { Some(b) => BODY, None => "" }', 'match enum': 'match s.e { E.One(b) => BODY, E.Two { t, n } => "", E.No => "" }',
    'match bound late': '{ let t = match s.o { Some(b) => BODY, None => "" }; t }', 'let else': '{ let Some(b) = s.o else { return }; BODY }', 'tuple': '{ let (b, n) = s.p; BODY }', 'struct': '{ let P { t: b } = s.k; BODY }',
    'match tuple': 'match s.p { (b, 1) => BODY, _ => "" }', 'match two': 'match (s.o, s.k.t.len) { (Some(b), 900) => "", (Some(b), _) => BODY, _ => "" }', 'if and': 'if s.o is Some(b) && b.len > 2 { BODY } else { "" }',
    'for': '{ var r = ""; for b in s.v { r = BODY }; r }', 'of a call': 'if part(s) is Some(b) { BODY } else { "" }', 'match a call': 'match part(s) { Some(b) => BODY, None => "" }', 'while': '{ var n = 0; var r = ""; while n < 2 && s.v.last() is Some(b) { r = BODY; n += 1 }; r }',
    'nested': 'if s.o is Some(b) { match s.e { E.One(q) => BODY, _ => "" } } else { "" }', 'closure in it': 'if s.o is Some(b) { let g = || BODY; g() } else { "" }', 'item': 'match s.v { [b, ..] => BODY, _ => "" }',
    'taken': 'match move s.o { Some(b) => BODY, None => "" }', 'taken item': '{ let Some(b) = move s.o else { return }; BODY }', 'kept var': '{ var r = ""; if s.o is Some(b) { r = BODY }; r }',
}
PUT = {
    'if mut': ('var o: Option<str> = Some(y)', 'if o is Some(mut t) { t = S }', 'o else { "" }'), 'match mut': ('var o: Option<str> = Some(y)', 'match o { Some(mut t) => { t = S }, None => {} }', 'o else { "" }'),
    'match enum mut': ('var o = W.Has(y)', 'match o { W.Has(mut t) => { t = S }, _ => {} }', 'match o { W.Has(t) => t, _ => "" }'), 'match field mut': ('var o = W.Two { a: y, b: y }', 'match o { W.Two { mut a, b } => { a = S }, _ => {} }', 'match o { W.Two { a, b } => a, _ => "" }'),
    'let mut struct': ('var o = O { a: y, b: y }', '{ let O { mut a, b } = mut o; a = S }', 'o.a'), 'let mut tuple': ('var o = (y, 1)', '{ let (mut a, _) = mut o; a = S }', 'o.0'), 'for mut': ('var o: Vec<str> = [y, y]', 'for mut t in mut o { t = S }', 'o[0]'),
    'let else mut': ('var o: Option<str> = Some(y)', '{ let Some(mut t) = mut o else { return }; t = S }', 'o else { "" }'), 'nested mut': ('var o: Option<(str, u8)> = Some((y, 1))', 'if o is Some((mut t, n)) { t = S }', '{ let Some((t, n)) = o else { return }; t }'),
    'function says': ('var o: Option<str> = Some(y)', 'fills(mut o, S)', 'o else { "" }'), 'call mut': ('var o: Option<str> = Some(y)', 'if some(mut o) is Some(mut t) { t = S }', 'o else { "" }'),
    'closure mut': ('var o: Option<str> = Some(y)', '{ let g = |s: str| { if o is Some(mut t) { t = s } }; g(S) }', 'o else { "" }'), 'list in option': ('var o: Option<Vec<str>> = Some([])', 'if o is Some(mut t) { t.push(S) }', '{ let Some(v) = o else { return }; v[0] }'),
    'cell in option': ('let o: Option<Ref<str>> = Some(Ref.new(y))', 'if o is Some(t) { t.set(S) }', 'if o is Some(t) { t.get() } else { "" }'), 'last mut': ('var o: Vec<str> = [y]', 'if o.last_mut() is Some(mut t) { t = S }', 'o[0]'),
    'map mut': ('var o: Map<u8, str> = Map.new()', '{ o.insert(1, y); if o.get_mut(1) is Some(mut t) { t = S } }', '{ let Some(t) = o.get(1) else { return }; t }'), 'replace': ('var o: Option<str> = Some(y)', 'if o is Some(mut t) { let old = replace(mut t, S) }', 'o else { "" }'),
    'any mut': ('var o: Option<A> = Some(A { s: y })', 'if o is Some(mut t) { let m: mut any Says = mut t; m.set(S) }', 'if o is Some(t) { t.s } else { "" }'),
}
FILL = 'fn fills(mut o: Option<str> from s, s: str) { match o { Some(mut t) => { t = s }, None => {} } }\n' + SAYS
ENDED = {
    'set below': ('var o: Option<String> = Some(made(y, 3)); var q: Option<String> = Some(made(y, 4))', 'if o is Some(b) { let k = b[..]; X = None; k.len } else { 0 }', 'o', 'q'),
    'match set below': ('var o: Option<String> = Some(made(y, 3)); var q: Option<String> = Some(made(y, 4))', 'match o { Some(b) => { X = Some(made(y, 9)); b.len }, None => 0 }', 'o', 'q'),
    'list grows': ('var o = mk(y); var q = mk(y)', 'if o.first() is Some(b) { X.push(made(y, 9)); b.len } else { 0 }', 'o', 'q'),
    'list grows in a loop': ('var o = mk(y); var q = mk(y)', '{ var n = 0; for b in o { X.push(made(y, 9)); n += b.len }; n }', 'o', 'q'),
    'enum changes': ('var o = E.One(made(y, 3)); var q = E.One(made(y, 4))', 'match o { E.One(b) => { X = E.No; b.len }, _ => 0 }', 'o', 'q'),
    'changed by a call': ('var o: Option<String> = Some(made(y, 3)); var q: Option<String> = Some(made(y, 4))', 'if o is Some(b) { empty(mut X); b.len } else { 0 }', 'o', 'q'),
    'moved below': ('let o: Option<String> = Some(made(y, 3)); let q: Option<String> = Some(made(y, 4))', 'if o is Some(b) { let gone = move X; b.len } else { 0 }', 'o', 'q'),
    'changed by a closure': ('var o: Option<String> = Some(made(y, 3)); var q: Option<String> = Some(made(y, 4))', '{ let g = || { X = None }; if o is Some(b) { g(); b.len } else { 0 } }', 'o', 'q'),
    'guard changes': ('var o: Option<String> = Some(made(y, 3)); var q: Option<String> = Some(made(y, 4))', 'match o { Some(b) if clears(mut X) => b.len, _ => 0 }', 'o', 'q'),
    'item set': ('var o = mk(y); var q = mk(y)', 'match o { [b, ..] => { X[0] = made(y, 9); b.len }, _ => 0 }', 'o', 'q'),
    'struct field': ('var o = P { t: made(y, 3) }; var q = P { t: made(y, 4) }', '{ let P { t } = o; X.t = made(y, 9); t.len }', 'o', 'q'),
}
USED_UP = {
    'option': 'let o = Some(G); let n = if o is Some(f) { f() } else { 0 }; let m = if o is Some(f) { f() } else { 0 }; n + m', 'list': 'let o = [G]; var n = 0usize; for f in o { n += f() }; for f in o { n += f() }; n', 'match': 'let o = Some(G); let n = match o { Some(f) => f(), None => 0 }; n + if o is Some(f) { f() } else { 0 }',
    'struct': 'let o = Has { f: G, n: 1 }; let Has { f, n } = o; f() + n + (o.f)()', 'enum': 'let o = Way.One(G); let n = match o { One(f) => f(), No => 0 }; n + match o { One(f) => f(), No => 0 }', 'tuple': 'let o = (G, 1usize); let (f, n) = o; f() + n + (o.0)()', 'twice': 'let f = G; f() + f()', 'loop': 'let f = G; var n = 0usize; for i in 0..2usize { n += f() }; n',
    'handed on': 'let o = Some(G); if o is Some(f) { twice_run(f) } else { 0 }', 'let else': 'let o = Some(G); let Some(f) = o else { return }; f() + f()', 'in a closure': 'let o = Some(G); let q = || if o is Some(f) { f() } else { 0 }; q() + q()',
}
USES = 'struct Has<F> { f: F, n: usize }\nenum Way<F> { One(F), No }\nfn eats(move s: String) -> usize { s.len }\nfn twice_run(f: fn() -> usize) -> usize { f() + f() }\n'
EMPTY = 'fn empty(mut o: Option<String>) { o = None }\nfn clears(mut o: Option<String>) -> bool { o = None; true }\n'

DEFAULTS = [
    ('hands on', 'trait Go { fn get(self, s: str) -> str; fn go(self, l: [String], y: str) -> str { self.get(S) } }\nstruct X {}\nimpl Go for X { fn get(self, s: str) -> str { s } }\n', 'X {}.go(l, y)'),
    ('hands on generic', 'trait Go { fn get(self, s: str) -> str; fn go(self, l: [String], y: str) -> str { self.get(S) } }\nstruct X {}\nimpl Go for X { fn get(self, s: str) -> str { s } }\nfn run<T: Go>(t: T, l: [String], y: str) -> str { t.go(l, y) }\n', 'run(X {}, l, y)'),
    ('hands on, says', 'trait Go { fn get(self, s: str) -> str from s; fn go(self, l: [String], y: str) -> str from y { self.get(S) } }\nstruct X {}\nimpl Go for X { fn get(self, s: str) -> str from s { s } }\n', 'X {}.go(l, y)'),
    ('its own', 'trait Go { fn get(self, s: str) -> str from s; fn go(self, y: str) -> str needs Alloc { let l = mk(y); self.get(S) } }\nstruct X {}\nimpl Go for X { fn get(self, s: str) -> str from s { s } }\n', 'X {}.go(y)'),
    ('its own, silent', 'trait Go { fn get(self, l: [String], y: str) -> str; fn go(self, y: str) -> str needs Alloc { let l = mk(y); self.get(l, y) } }\nstruct X {}\nimpl Go for X { fn get(self, l: [String], y: str) -> str { S } }\n', 'X {}.go(y)'),
    ('callback', 'trait Go { fn each<T, U>(self, l: [T], f: fn(view T) -> U) -> U { f(l[0]) } }\nstruct X {}\nimpl Go for X {}\n', 'X {}.each(l, F)'),
    ('callback generic', 'trait Go { fn each<T, U>(self, l: [T], f: fn(view T) -> U) -> U { f(l[0]) } }\nstruct X {}\nimpl Go for X {}\nfn run<G: Go, T, U>(g: G, l: [T], f: fn(view T) -> U) -> U { g.each(l, f) }\n', 'run(X {}, l, F)'),
    ('callback through', 'trait Go { fn one<T, U>(self, x: view T, f: fn(view T) -> U) -> U; fn each<T, U>(self, l: [T], f: fn(view T) -> U) -> U { self.one(l[0], f) } }\nstruct X {}\nimpl Go for X { fn one<T, U>(self, x: view T, f: fn(view T) -> U) -> U { f(x) } }\n', 'X {}.each(l, F)'),
    ('callback of its own', 'trait Go { fn text(self) -> String needs Alloc; fn with<U>(self, f: fn(view String) -> U) -> U needs Alloc { let t = self.text(); f(t) } }\nstruct X {}\nimpl Go for X { fn text(self) -> String needs Alloc { made("own", 1) } }\n', 'X {}.with(F)'),
    ('callback of its own ()', 'trait Go { fn text(self) -> String needs Alloc; fn with<U>(self, f: fn(view String) -> U from ()) -> U needs Alloc { let t = self.text(); f(t) } }\nstruct X {}\nimpl Go for X { fn text(self) -> String needs Alloc { made("own", 1) } }\n', 'X {}.with(F)'),
    ('stores', 'trait Go { fn put(mut self, s: str); fn both(mut self, s: str) { self.put(s) } }\nstruct X { s: str }\nimpl Go for X { fn put(mut self, s: str) { self.s = s } }\n', ('var o = X { s: y }', 'o.both(S)', 'o.s')),
    ('stores, says', 'trait Go { fn put(mut self from s, s: str); fn both(mut self from s, s: str) { self.put(s) } }\nstruct X { s: str }\nimpl Go for X { fn put(mut self from s, s: str) { self.s = s } }\n', ('var o = X { s: y }', 'o.both(S)', 'o.s')),
    ('stores in what is lent', 'trait Go { fn into(self, mut o: Vec<str> from s, s: str) needs Alloc { o.push(s) } }\nstruct X {}\nimpl Go for X {}\n', ('var o: Vec<str> = []', 'X {}.into(mut o, S)', 'o[0]')),
    ('stores in what is lent, silent', 'trait Go { fn add(self, mut o: Vec<str>, s: str) needs Alloc; fn into(self, mut o: Vec<str>, s: str) needs Alloc { self.add(mut o, s) } }\nstruct X {}\nimpl Go for X { fn add(self, mut o: Vec<str>, s: str) needs Alloc { o.push(s) } }\n', ('var o: Vec<str> = []', 'X {}.into(mut o, S)', 'o[0]')),
    ('behind any', 'trait Go { fn get(self, s: str) -> str; fn go(self, s: str) -> str { self.get(s) } }\nstruct X {}\nimpl Go for X { fn get(self, s: str) -> str { s } }\n', '{ let a: any Go = X {}; let u = a.go(S); u }'),
    ('stores behind any', 'trait Go { fn put(mut self from s, s: str); fn both(mut self from s, s: str) { self.put(s) }; fn seen(self) -> str from self }\nstruct X { s: str }\nimpl Go for X { fn put(mut self from s, s: str) { self.s = s } fn seen(self) -> str from self { self.s } }\n', ('var o: any Go = X { s: y }', 'o.both(S)', 'o.seen()')),
    ('iterates', 'trait Go { fn all(self, l: [String], y: str) -> Iter<str> { for b in l { yield BODY } } }\nstruct X {}\nimpl Go for X {}\n', 'X {}.all(l, y).last() else { "" }'),
    ('iterates its own', 'trait Go { fn all(self, y: str) -> Iter<str> needs Alloc { let l = mk(y); for b in l { yield BODY } } }\nstruct X {}\nimpl Go for X {}\n', 'X {}.all(y).last() else { "" }'),
    ('iterates a callback', 'trait Go { fn all<T, U>(self, l: [T], f: fn(view T) -> U) -> Iter<U> { for b in l { yield f(b) } } }\nstruct X {}\nimpl Go for X {}\n', 'X {}.all(l, F).last() else { "" }'),
    ('associated type', 'trait Go { type V; fn see(self, l: [String], y: str) -> Self.V; fn go(self, l: [String], y: str) -> Self.V { self.see(l, y) } }\nstruct X {}\nimpl Go for X { type V = str; fn see(self, l: [String], y: str) -> str { S } }\n', 'X {}.go(l, y)'),
    ('associated type of its own', 'trait Go { type V; fn see(self, l: [String], y: str) -> Self.V; fn go(self, y: str) -> Self.V needs Alloc { let l = mk(y); self.see(l, y) } }\nstruct X {}\nimpl Go for X { type V = str; fn see(self, l: [String], y: str) -> str { S } }\n', 'X {}.go(y)'),
    ('overridden', 'trait Go { fn go(self, l: [String], y: str) -> str { y } }\nstruct X {}\nimpl Go for X { fn go(self, l: [String], y: str) -> str { S } }\nfn run<T: Go>(t: T, l: [String], y: str) -> str { t.go(l, y) }\n', 'run(X {}, l, y)'),
    ('matches', 'trait Go { fn of(self, s: Option<String>, y: str) -> str { match s { Some(b) => BODY, None => "" } } }\nstruct X {}\nimpl Go for X {}\n', '{ let s = Some(made(y, 3)); X {}.of(s, y) }'),
    ('cell', 'trait Go { fn slot(self) -> Ref<str> from self; fn put(self from s, s: str) { self.slot().set(s) } }\nstruct X { c: Ref<str> }\nimpl Go for X { fn slot(self) -> Ref<str> from self { self.c } }\n', ('let o = X { c: Ref.new(y) }', 'o.put(S)', 'o.c.get()')),
    ('cell, silent', 'trait Go { fn slot(self) -> Ref<str>; fn put(self, s: str) { self.slot().set(s) } }\nstruct X { c: Ref<str> }\nimpl Go for X { fn slot(self) -> Ref<str> { self.c } }\n', ('let o = X { c: Ref.new(y) }', 'o.put(S)', 'o.c.get()')),
]

FAILS = 'move fn(P) -> u32 fails Bad'
OWN = 'let p = P { t: made("own", 7) }; '
FAILING = {
    'lent': (f'fn own(g: fn(P) -> u32 fails Bad) -> u32 fails Bad needs Alloc {{ {OWN}g(p)? }}\n', 'own(F)'),
    'lent ()': (f'fn own(g: fn(P) -> u32 fails Bad from ()) -> u32 fails Bad needs Alloc {{ {OWN}g(p)? }}\n', 'own(F)'),
    'open error': (f'fn own<E>(g: fn(P) -> u32 fails E) -> u32 fails E needs Alloc {{ {OWN}g(p)? }}\n', 'own(F)'),
    'open error ()': (f'fn own<E>(g: fn(P) -> u32 fails E from ()) -> u32 fails E needs Alloc {{ {OWN}g(p)? }}\n', 'own(F)'),
    'moved': (f'fn own(move g: {FAILS}) -> u32 fails Bad needs Alloc {{ {OWN}g(p)? }}\n', 'own(move F)'),
    'moved ()': (f'fn own(move g: {FAILS} from ()) -> u32 fails Bad needs Alloc {{ {OWN}g(p)? }}\n', 'own(move F)'),
    'field': (f'struct K {{ g: {FAILS} }}\nfn own(k: K) -> u32 fails Bad needs Alloc {{ {OWN}(k.g)(p)? }}\n', 'own(K { g: move F })'),
    'field ()': (f'struct K {{ g: {FAILS} from () }}\nfn own(k: K) -> u32 fails Bad needs Alloc {{ {OWN}(k.g)(p)? }}\n', 'own(K { g: move F })'),
    'list': (f'fn own(k: [{FAILS}]) -> u32 fails Bad needs Alloc {{ {OWN}k[0](p)? }}\n', 'own([move F])'),
    'option ()': (f'fn own(k: Option<{FAILS} from ()>) -> u32 fails Bad needs Alloc {{ {OWN}if k is Some(g) {{ g(p)? }} else {{ 3 }} }}\n', 'own(Some(move F))'),
    'handed on': (f'fn own(g: fn(P) -> u32 fails Bad) -> u32 fails Bad needs Alloc {{ {OWN}g(p)? }}\nfn on(g: fn(P) -> u32 fails Bad) -> u32 fails Bad needs Alloc {{ own(|p| g(p)?)? }}\n', 'on(F)'),
    'given what it shows': ('fn own(p: P, g: fn(P) -> u32 fails Bad from ()) -> u32 fails Bad from g { g(p)? }\n', 'let p = P { t: made(y, 8) }; own(p, F)'),
    'says what it shows': ('fn own(p: P, g: fn(q: P) -> u32 fails Bad from q) -> u32 fails Bad from (p, g) { g(p)? }\n', 'let p = P { t: made(y, 8) }; own(p, F)'),
    'trait': (f'trait Runs {{ fn run(self, g: fn(P) -> u32 fails Bad from ()) -> u32 fails Bad needs Alloc {{ {OWN}g(p)? }} }}\nstruct X {{}}\nimpl Runs for X {{}}\n', 'let x = X {}; x.run(F)'),
    'address ()': (f'fn own(g: static fn(P) -> u32 fails Bad from ()) -> u32 fails Bad needs Alloc {{ {OWN}g(p)? }}\n', 'own(named)'),
}
FAILING_HELD = {'inline': ('', '|b| G'), 'let': ('let c = |b: P| G; ', 'c'), 'typed': (f'let c: {FAILS} = move |b| G; ', 'c'), 'typed ()': (f'let c: {FAILS} from () = move |b| G; ', 'c'), 'from b': ('let c: move fn(b: P) -> u32 fails Bad from b = move |b| G; ', 'c'), 'wrapped': (f'let c: {FAILS} = move |b| G; ', '|b| c(b)?'), 'named': ('', 'named')}


def whole(decl, let, form):
    if isinstance(form, tuple):
        first, put, show = form
        body = f'    {first}\n    {{ let l = mk(y); {let}{put} }}\n    let z = [made("zz", 7), made("zz", 8)]\n    let r = {show}\n'
    else:
        body = f'    let r = {{ let l = mk(y); {let}{form} }}\n    let z = [made("zz", 7), made("zz", 8)]\n'
    return f'{decl}fn work(y: str) needs Alloc, Out {{\n{body}    Out.println("{{r}} {{z.len}}")\n}}\n'


def filled(decl, form):
    text = decl + (' '.join(form) if isinstance(form, tuple) else form)
    subst = lambda v, a, b: tuple(re.sub(a, lambda _: b, x) for x in v) if isinstance(v, tuple) else re.sub(a, lambda _: b, v)
    if re.search(r'\bF\b', text):
        for held, (let, given) in HELD.items():
            for tag, bodies in BODIES.items():
                for body in bodies:
                    g = given.replace('BODY', body)
                    yield tag, held, whole(decl, let.replace('BODY', body), subst(subst(form, r'\bmove F\b', g if g.startswith('move') else 'move ' + g), r'\bF\b', g))
    elif 'BODY' in text:
        for tag, bodies in BODIES.items():
            for body in bodies:
                yield tag, 'body', whole(decl.replace('BODY', body), '', subst(form, 'BODY', body))
    else:
        for tag, views in VIEWS.items():
            for view in views:
                yield tag, 'view', whole(re.sub(r'\bS \}', lambda _: view + ' }', re.sub(r'\(S\)', lambda _: f'({view})', decl)), '', subst(form, r'(?<![:.\w] )\bS\b(?! \{)|(?<=s: )S\b|(?<=b: )S\b|(?<== )S\b', view))


def traits():
    for name, decl, form in TRAITS:
        for tag, held, text in filled(decl, form):
            yield tag, name, held, text


def generators():
    for (start, (decl, call)) in STARTS.items():
        for end, form in ENDS.items():
            form = re.sub(r'\bI\b', lambda _: call, form)
            if start == 'method':
                form = '{ let g = G { f: move F }; ' + (form[2:] if form.startswith('{ ') and form.endswith(' }') and form.count('}') == 1 else form + ' }')
            for tag, held, text in filled(decl, form):
                yield tag, f'{start} {end}', held, text
    for feed, (decl, call) in FEEDS.items():
        for end, form in ENDS.items():
            for tag, held, text in filled(decl, re.sub(r'\bI\b', lambda _: call, form)):
                yield tag, f'{feed} {end}', held, text


def lent():
    for name, form in READ.items():
        for where in ('s', 'the caller'):
            decl = LENT if where == 's' else LENT + f'fn look(s: S, y: str) -> str {{ {form.replace("return", "return y")} }}\n'
            if where != 's' and 'move ' in form:
                continue
            for tag, held, text in filled(decl, '{ let s = s_of(y); ' + form + ' }' if where == 's' else '{ let s = s_of(y); look(s, y) }'):
                yield tag, f'{name} in {where}', held, text
    for name, form in PUT.items():
        for tag, held, text in filled(LENT + FILL, form):
            yield tag, name, held, text
    for name, (first, form, itself, other) in ENDED.items():
        for tag, x in (('WRONG', itself), ('right', other)):
            shown = f'{{ {first}; let n = {re.sub(r"X", x, form)}; if n > 0 {{ y }} else {{ "k" }} }}'
            yield tag, name, 'ended', whole(LENT + EMPTY, '', shown)
    for name, form in USED_UP.items():
        for tag, made_ in (('WRONG', '(move || eats(move x))'), ('right', '(move || x.len)')):
            yield tag, f'used up {name}', 'closure', whole(USES, '', f'{{ let x = made(y, 3); {form.replace("G", made_)} }}').replace('{r} {z.len}', '{if r > 2 { y } else { "k" }} {z.len}')


def defaults():
    for name, decl, form in DEFAULTS:
        for tag, held, text in filled(decl, form):
            yield tag, name, held, text


def errors():
    for name, (decl, form) in FAILING.items():
        for held, (let, given) in FAILING_HELD.items():
            for tag, bodies in BODIES.items():
                for body in bodies:
                    if (name == 'address ()' or held == 'named') and (name == 'address ()') != (held == 'named') or held == 'named' and 'y' in body:
                        continue
                    fails = f'{{ if b.t.len > 2 {{ fail Bad {{ m: {re.sub(chr(92) + "bb" + chr(92) + "b", "b.t", body)} }} }}; 1 }}'
                    g = given.replace('G', fails)
                    before, _, form_ = form.rpartition('; ')
                    call = re.sub(r'\bF\b', lambda _: g, form_.replace('move F', 'move ' + g if g != 'c' else 'move c'))
                    named = f'fn named(b: P) -> u32 fails Bad{" from ()" if tag == "right" else ""} {fails}\n' if held == 'named' else ''
                    yield tag, name, held, whole(f'struct Bad {{ m: str }}\n{named}{decl}', let.replace('G', fails).replace('c = |', 'c = move |' if 'move F' in form else 'c = |') + (before + '; ' if before else ''), f'match try {call} {{ Ok(n) => "no", Err(e) => e.m }}')


HOLDERS = '''struct Seen<T> { v: view T }
struct Win<T> { all: [T], from: usize }
struct Pair<A, B> { a: view A, b: view B }
struct May<T> { o: (view T)?, n: u32 }
enum At<T> { One(view T), No }
struct Deep<T> { s: Seen<T>, n: u32 }
struct In { s: String }
fn seen<T>(t: T) -> Seen<T> { Seen { v: t } }
fn says<T>(t: T) -> Seen<T> from t { Seen { v: t } }
fn of_text(t: String) -> Seen<String> { Seen { v: t } }
fn of_part(i: In) -> Seen<String> { Seen { v: i.s } }
fn of_parts(i: [In]) -> Seen<String> { Seen { v: i[0].s } }
fn one_of<T>(a: T, b: T) -> Seen<T> { if a.len_of() > 0 { Seen { v: a } } else { Seen { v: b } } }
fn win<T>(all: [T]) -> Win<T> { Win { all, from: 0 } }
fn may<T>(t: T) -> May<T> { May { o: Some(t), n: 1 } }
fn at<T>(t: T) -> At<T> { At.One(t) }
fn deep<T>(t: T) -> Deep<T> { Deep { s: seen(t), n: 1 } }
fn pair<A, B>(a: A, b: B) -> Pair<A, B> { Pair { a, b } }
fn wins<T>(l: [T]) -> Iter<Win<T>> { for i in 0..l.len { yield Win { all: l, from: i } } }
fn each_seen<T>(l: [T]) -> Iter<Seen<T>> { for x in l { yield Seen { v: x } } }
fn through<T, U>(t: T, f: fn(Seen<T>) -> U) -> U { f(Seen { v: t }) }
impl<T> Win<T> { fn first(self) -> view T { self.all[self.from] } fn next(self) -> Win<T> { Win { all: self.all, from: self.from + 1 } } fn seen(self) -> Seen<T> { Seen { v: self.all[self.from] } } }
impl<T> Seen<T> { fn put(mut self from t, t: T) { self.v = t } fn again(self) -> Seen<T> { Seen { v: self.v } } fn get(self) -> view T { self.v } }
fn put<T>(mut s: Seen<T> from t, t: T) { s.v = t }
fn put_text(mut s: Seen<String> from t, t: String) { s = Seen { v: t } }
trait Shows { type Of; fn show(self) -> Seen<Self.Of> }
impl Shows for In { type Of = String; fn show(self) -> Seen<String> { Seen { v: self.s } } }
fn shown<X: Shows>(x: X) -> Seen<X.Of> { x.show() }
'''.replace('if a.len_of() > 0 { Seen { v: a } } else { Seen { v: b } }', 'let l = [seen(a), seen(b)]; l[0].again()')
MADE_HOLDERS = {
    'literal': 'Seen { v: V }', 'function': 'seen(V)', 'says': 'says(V)', 'of a text': 'of_text(V)', 'of a part': 'of_part(INS[0])', 'of parts': 'of_parts(INS)', 'one of two': 'one_of(far[1], V)', 'one of two turned': 'one_of(V, far[1])', 'again': 'seen(V).again()', 'got': 'Seen { v: seen(V).get() }',
    'window': 'win(LIST).seen()', 'next': 'win(LIST).next().seen()', 'first': 'seen(win(LIST).first())', 'deep': 'deep(V).s', 'pair': '{ let p = pair(3u32, V); Seen { v: p.b } }', 'pair literal': '{ let p = Pair { a: far[1], b: V }; Seen { v: p.b } }',
    'may': '{ let Some(t) = may(V).o else { return }; seen(t) }', 'at': 'match at(V) { One(t) => seen(t), No => return }', 'iterated': 'each_seen(LIST).last() else { return }', 'iterated windows': '{ let Some(w) = wins(LIST).next() else { return }; w.seen() }', 'collected': '{ let all: Vec<Seen<String>> = each_seen(LIST).collect(); all[1] }',
    'callback': 'through(V, |s| s)', 'closure': '{ let f = |t: view String| Seen { v: t }; f(V) }', 'trait': 'INS[0].show()', 'trait generic': 'shown(INS[0])', 'if': 'if y.len > 90 { seen(far[1]) } else { seen(V) }', 'tuple': '(seen(V), 1).0', 'mapped': 'LIST.iter().map(|x| seen(x)).last() else { return }', 'option': 'Some(seen(V)) else { return }',
}
PUT_HOLDERS = {
    'set': 'o = H', 'field': 'o.v = V', 'method': 'o.put(V)', 'function': 'put(mut o, V)', 'function of texts': 'put_text(mut o, V)', 'closure': '{ let g = || { o = H }; g() }', 'closure given': '{ let g = |t: view String| { o.v = t }; g(V) }', 'replaced': '{ let old = replace(mut o, H) }', 'in a branch': 'if y.len < 90 { o = H }', 'in a loop': 'for x in LIST { o = seen(x) }', 'matched': 'match Some(H) { Some(h) => { o = h }, None => {} }',
}


def holders():
    ways = [(f'made: {name}', ('var o = seen(far[1])', 'o = ' + form, 'o.v')) for name, form in MADE_HOLDERS.items()]
    ways += [(f'put: {name}', ('var o = seen(far[1])', form, 'o.v')) for name, form in PUT_HOLDERS.items()]
    ways += [(f'listed: {name}', ('var o: Vec<Seen<String>> = []', f'o.push({form})', 'o[0].v')) for name, form in MADE_HOLDERS.items() if 'return' not in form]
    ways += [(f'in a cell: {name}', ('let o = Ref.new(seen(far[1]))', f'o.set({form})', 'o.get().v')) for name, form in MADE_HOLDERS.items() if 'return' not in form]
    for name, (first, put, show) in ways:
        for tag, v, list_, ins in (('WRONG', 'l[1]', 'l', 'mine'), ('right', 'far[1]', 'far', 'theirs')):
            body = re.sub(r'\bH\b', 'seen(V)', put)
            body = re.sub(r'\bINS\b', ins, re.sub(r'\bLIST\b', list_, re.sub(r'\bV\b', v, body)))
            yield tag, name, 'view', whole(HOLDERS, '', (f'let far = mk(y); let theirs = [In {{ s: made(y, 2) }}]; {first}', f'let mine = [In {{ s: made(y, 2) }}]; {body}', f'if {show}[..] == far[1][..] {{ y }} else {{ "k" }}'))
    for name, form in MADE_HOLDERS.items():
        for tag, x in (('WRONG', 'a'), ('right', 'b')):
            made_ = re.sub(r'\bINS\b', 'ia', re.sub(r'\bLIST\b', 'a', re.sub(r'\bV\b', 'a[1]', form))).replace('far[1]', 'c[1]')
            change = f'i{x}[0].s = made(y, 9)' if 'INS' in form else f'{x}[1] = made(y, 9)'
            shown = f'{{ var a = mk(y); var b = mk(y); let c = mk(y); var ia = [In {{ s: made(y, 2) }}]; var ib = [In {{ s: made(y, 2) }}]; let o = {made_}; {change}; if o.v[..] == c[1][..] {{ y }} else {{ "k" }} }}'
            yield tag, f'changed: {name}', 'ended', whole(HOLDERS, '', shown)


KINDS = {'holders': holders, 'traits': traits, 'generators': generators, 'lent': lent, 'defaults': defaults, 'errors': errors}
MAIN = 'fn main() needs Alloc, Out { provide Alloc = Heap {}; work("why") }\n'
SAME = 'use std.macros.{Code, MacroError, Tokens}\nmacro same(input: Tokens) -> Code { quote { $input } }\nmacro item(input: Tokens) -> Code { quote { $input } }\n'


def written(text):
    decls, work = text.split('fn work(', 1)
    block = re.search(r'\{ let l = mk\(y\); (.*) \}\n', work)
    yield 'plain', HEAD + text + MAIN
    if block:
        inner = f'{{ let l = mk(y); same! {{ {{ {block[1]} }} }} }}\n'
        yield 'by a macro', SAME + HEAD + decls + 'fn work(' + work.replace(block[0], inner) + MAIN
    yield 'all by a macro', SAME + HEAD + 'item! {\n' + text + '}\n' + MAIN


def ask(dream, f, how):
    r = subprocess.run([dream, how, str(f)], capture_output=True, text=True, timeout=60)
    return re.findall(r'error (E\d+): (.*)', r.stderr + r.stdout), r


def judge(case):
    k, (family, tag, name, held, way, text) = case
    f = D / f'{family}{k}.dream'
    f.write_text(text)
    codes, r = ask(NEW, f, 'run' if tag == 'right' else 'check')
    if codes:
        no_program = any(not c.startswith('E05') for c, _ in codes)
        kind = f'{tag} no program' if no_program else f'{tag} refused'
    elif tag == 'WRONG':
        kind = 'WRONG ACCEPTED'
    else:
        kind = 'right ran' if r.returncode == 0 and re.fullmatch(r'(why|k) 2\n', r.stdout) else 'right RAN WRONG'
    before = 'refused' if OLD and ask(OLD, f, 'check')[0] else 'accepted' if OLD else ''
    return kind, before, family, name, held, way, k, codes[:1] or r.stdout[:60] + r.stderr[-90:]


def main():
    D.mkdir(exist_ok=True)
    kinds = [a for a in sys.argv[1:] if a in KINDS] or list(KINDS)
    ways = 'macros' in sys.argv[1:]
    all_ = [(family, tag, name, held, way, whole_) for family in kinds for tag, name, held, text in KINDS[family]() for way, whole_ in written(text) if ways or way == 'plain']
    step = next((int(a) for a in sys.argv[1:] if a.isdigit()), 1)
    all_ = [x for i in range(0, len(all_), 3 if ways else 1) if i // (3 if ways else 1) % step == 0 for x in all_[i:i + (3 if ways else 1)]]
    with cf.ThreadPoolExecutor(int(os.environ.get('JOBS') or 5)) as pool:
        found = list(pool.map(judge, enumerate(all_)))
    for family in kinds:
        print(family, dict(collections.Counter(x[0] for x in found if x[2] == family)), dict(collections.Counter(f'{x[0]}, {x[1]} before' for x in found if x[2] == family and x[1])) if OLD else '')
    for what in ('WRONG ACCEPTED', 'right RAN WRONG', 'right refused', 'right no program', 'WRONG no program'):
        l = [x for x in found if x[0] == what]
        groups = collections.Counter((x[2], x[3], x[5]) for x in l)
        for (family, name, way), n in groups.most_common(int(os.environ.get('MOST') or 12)):
            first = next(x for x in l if (x[2], x[3], x[5]) == (family, name, way))
            print(what, n, family, '/', name, '/', way, '/', first[4], D / f'{family}{first[6]}.dream', first[7])
    if ways:
        plain, odd = {}, collections.Counter()
        for x, (_, _, _, _, way, _) in zip(found, all_):
            key = (x[2], x[3], x[4])
            if way == 'plain':
                last = x
            elif x[0] != last[0]:
                odd[(last[0], x[0], way, x[2], x[3], str(D / f'{x[2]}{x[6]}.dream'))] += 1
        for k, n in odd.most_common(20):
            print('ANOTHER VERDICT', n, *k)
    return any(x[0] in ('WRONG ACCEPTED', 'right RAN WRONG') for x in found)


if __name__ == '__main__':
    sys.exit(main())
