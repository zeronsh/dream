import collections, concurrent.futures as cf, os, pathlib, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/release/dream'))
D = pathlib.Path(tempfile.gettempdir()) / 'lasting_fields'
JOBS = int(os.environ.get('JOBS') or 5)
HEAD = '''use std.lock.Lock
use std.thread.threads
use std.refs.{Cells, Ref}
use std.task.{Channel, Io}
struct Card { title: T from () = D, n: u64 = 0 }
struct Both { title: T from (), beside: T }
struct Tag(T from ())
struct Named<V> { title: T from (), other: V }
struct Outer { card: Card, n: u64 }
struct Perhaps { title: Option<T> from () = None }
enum Mark { One(T from (), u64), Two { title: T from () }, Three }
struct Bad { title: T from () }
struct Plain { at: T }
struct Given<V> { v: V }
struct Word { text: String }
trait Says { fn says(self) -> T }
impl Says for Plain { fn says(self) -> T from self { self.at } }
trait Renamed: Owned { fn rename(mut self, to: T); fn shown(self) -> String needs Alloc }
service Names { fn first() -> T from self }
struct Known { name: T }
impl Names for Known { fn first(self) -> T { self.name } }
const FIXED: T = F
const TABLE: [Card] = [Card { title: F, n: 1 }, Card { title: D, n: 2 }]
fn lasting() -> T from () { FIXED }
fn same<V>(v: V) -> V { v }
fn first_of(a: T, b: T) -> T from a { a }
fn with_it(f: fn(T)) needs Alloc { MADE; f(made) }
fn given_by(f: fn() -> T) -> u64 { size(f()) }
fn set<V>(mut x: V, move v: V) { x = move v }
fn apply<A, B>(f: fn(A) -> B, a: A) -> B { f(a) }
fn size(t: T) -> u64 { var n = 7u64; SUM; n }
fn makes<B>(f: fn(T) -> B) -> B needs Alloc { MADE; f(made) }
fn one_of(l: [T], i: usize) -> T { l[i] }
fn card(title: T from ()) -> Card { Card { title } }
fn plainly(title: T) -> Card { Card { title: FIXED, n: size(title) } }
fn carded(n: u64, title: T from () = D, note: Option<T> from () = None) -> Card { Card { title: note else { title }, n } }
fn mapped<V>(other: V, title: T from ()) -> Named<V> { Named { title, other } }
fn moved(move title: T from ()) -> Card { Card { title } }
fn passed(t: T from ()) -> Card { card(t) }
fn itself(t: T from ()) -> T from () { t }
fn each(t: T from ()) -> Iter<Card> { yield card(t); yield Card { title: t } }
fn on(f: fn(T from ()) -> Card, t: T from ()) -> Card { f(t) }
fn by<V: Titles>(v: V, t: T from ()) -> Card { v.titled(t) }
impl Card { fn with(self, title: T from ()) -> Card { Card { title, n: self.n } } fn make(title: T from ()) -> Card { card(title) } }
trait Titles { fn titled(self, t: T from ()) -> Card; fn less(self, t: T from ()) -> u64 }
impl Titles for Plain { fn titled(self, t: T from ()) -> Card { card(t) } fn less(self, t: T) -> u64 { size(t) } }
service Makes { fn make(t: T from ()) -> Card }
struct Maker { k: u64 }
impl Makes for Maker { fn make(self, t: T from ()) -> Card { Card { title: t, n: self.k } } }
struct Holds { f: static fn(T from ()) -> Card, l: [static fn(T from ()) -> Card] }
fn fails_with(t: T) -> T from t fails Plain from t { if t.len > 0 { fail Plain { at: t } }; t }
'''
KINDS = {
    'str': dict(T='str', D='"x"', F='"fixed"', E='"', MADE='let own = "made {1 + 1}"; let made: str = own', SUM='for b in t.bytes() { n = n *% 31 +% b as u64 }', LIT='"written"', PART='{}[1..]'),
    'list': dict(T='[u64]', D='[]', F='[7, 8]', MADE='let own = [1u64, 2].to_vec(); let made: [u64] = own', SUM='for b in t { n = n *% 31 +% b }', LIT='[4, 5, 6]', PART='{}[1..]'),
    'names': dict(T='[str]', D='[]', F='["f", "g"]', MADE='let word = "w {1 + 1}"; let own = [word[..]].to_vec(); let made: [str] = own', SUM='for w in t { for b in w.bytes() { n = n *% 31 +% b as u64 } }', LIT='["q", "r"]', PART='{}[1..]'),
}
SHORT = {
    'parameter': ('', 't'),
    'part': ('', 'PART(t)'),
    'variable': ('MADE', 'made'),
    'owner': ('MADE', 'own'),
    'whole part': ('MADE', 'own[..]'),
    'leaked': ('', 'own_of(t).leak()'),
    'another field': ('let p = Plain { at: t }', 'p.at'),
    'other field beside': ('let b = Both { title: LIT, beside: t }', 'b.beside'),
    'method': ('let p = Plain { at: t }', 'p.says()'),
    'generic call': ('', 'same(t)'),
    'call': ('', 'first_of(t, LIT)'),
    'call of a list': ('', 'one_of([t, LIT], 0)'),
    'tuple': ('let (a, _) = (t, 1)', 'a'),
    'tuple part': ('let both = (1, t)', 'both.1'),
    'option': ('let Some(o) = Some(t) else { return 0 }', 'o'),
    'either': ('', 'if n > 2 { t } else { LIT }'),
    'other branch': ('', 'if n > 2 { LIT } else { t }'),
    'match': ('', 'match n { 0 => LIT, 1 => FIXED, _ => t }'),
    'block': ('', '{ let q = t; q }'),
    'changed name': ('var s: T = LIT; for i in 0..2 { if i > 0 { s = t } }', 's'),
    'changed later': ('var s: T = LIT; if n > 1 { s = t }', 's'),
    'pattern': ('let p = Plain { at: t }; let Plain { at } = p', 'at'),
    'generic field': ('let g = Given { v: t }', 'g.v'),
    'cell': ('let c = Ref.new(t)', 'c.get()'),
    'cells': ('let c = Cells.new(1, t)', 'c.at(0).get()'),
    'field of a cell': ('let c = Ref.new(Plain { at: t })', 'c.at'),
    'service': ('provide Names = Known { name: t }', 'Names.first()'),
    'error': ('', 'fails_with(t) catch { e => { e.at } }'),
    'list': ('let l = [LIT, t]', 'l[1]'),
    'vec': ('var l: Vec<T> = []; l.push(t)', 'l[0]'),
    'last of vec': ('var l: Vec<T> = []; l.push(t)', 'l.pop() else { LIT }'),
    'map': ('var m: Map<u64, T> = Map.new(); m.insert(1, t)', 'm.get(1) else { LIT }'),
    'closure': ('let f = || t', 'f()'),
    'boxed closure': ('let f: move fn() -> T = move || t', 'f()'),
    'any': ('let a: any Says = Plain { at: t }', 'a.says()'),
    'mut': ('var s: T = t', 's'),
    'iterator': ('let Some(i) = [t].iter().map(|x| x).next() else { return 0 }', 'i'),
    'lock': ('let l = Lock.new(own_of(t))', 'l.change(|mut x| x.clone()).leak()'),
}
OF_TEXT = {
    'interpolated': ('', '"a {n}"'),
    'trimmed': ('', 't.trim()'),
    'split': ('let Some(w) = t.split(\' \').next() else { return 0 }', 'w'),
    'field of a String': ('let w = Word { text: "w {n}" }', 'w.text'),
    'from bytes': ('let Some(w) = str.from_utf8(t.bytes()) else { return 0 }', 'w'),
    'to_string': ('', 't.to_string()'),
}
OF_LIST = {
    'written with a variable': ('', '[n, 2]'),
    'repeated': ('', '[n; 3]'),
    'array': ('let a = [n, n]', 'a'),
    'array written': ('let a = [1u64, 2]', 'a'),
}
OF_NAMES = {'written with a text': ('', '["a", s0]'), 'array': ('let a = ["b", s0]', 'a')}
LONG = {
    'literal': ('', 'LIT'),
    'constant': ('', 'FIXED'),
    'of a table': ('', 'TABLE[0].title'),
    'of a table by number': ('', 'TABLE[n as usize % 2].title'),
    'card': ('let k = Card { title: LIT }', 'k.title'),
    'card of a table': ('let k = TABLE[1]', 'k.title'),
    'field beside another': ('let b = Both { title: LIT, beside: t }', 'b.title'),
    'function': ('', 'lasting()'),
    'either': ('', 'if n > 2 { LIT } else { FIXED }'),
    'match': ('', 'match n { 0 => FIXED, _ => LIT }'),
    'variable': ('var s: T = FIXED; if n > 1 { s = TABLE[0].title }', 's'),
    'pattern': ('let Card { title, .. } = Card { title: LIT }', 'title'),
    'comptime': ('', 'comptime LIT'),
    'generic call': ('', 'same(FIXED)'),
    'tuple': ('let (a, _) = (FIXED, 1)', 'a'),
    'part': ('', 'PART(FIXED)'),
    'loop': ('var s: T = FIXED; for c in TABLE { s = c.title }', 's'),
    'option': ('let p = Perhaps { title: Some(LIT) }; let Some(o) = p.title else { return 0 }', 'o'),
    'closure': ('let f = || FIXED', 'f()'),
    'variant': ('let Mark.One(m, _) = Mark.One(LIT, 1) else { return 0 }', 'm'),
}
WAYS = {
    'literal': 'let c0 = Card { title: X }; size(c0.title)',
    'beside another': 'let c0 = Card { n: 3, title: X }; size(c0.title) + c0.n',
    'name of the field': 'let title: T = X; let c0 = Card { title }; size(c0.title)',
    'tuple struct': 'let c0 = Tag(X); size(c0.0)',
    'variant': 'let m0 = Mark.One(X, 1); if m0 is One(a0, _) { size(a0) } else { 0 }',
    'variant with names': 'let m0 = Mark.Two { title: X }; if m0 is Two { title } { size(title) } else { 0 }',
    'variant as a function': 'let c0: Tag = apply(Tag, X); size(c0.0)',
    'variant by map': 'let v0: T = X; let c0: Vec<Tag> = [v0].iter().map(Tag).collect(); size(c0[0].0)',
    'option map': 'let v0: T = X; let Some(c0) = Some(v0).map(|v0| Tag(v0)) else { return 0 }; size(c0.0)',
    'assigned': 'var c0 = Card {}; c0.title = X; size(c0.title)',
    'assigned in a loop': 'var c0 = Card {}; for i0 in 0..3u64 { if i0 == 1 { c0.title = X } }; size(c0.title)',
    'assigned at one side': 'var c0 = Card {}; if n > 1 { c0.title = X }; size(c0.title)',
    'field of a field': 'var o0 = Outer { card: Card {}, n: 1 }; o0.card.title = X; size(o0.card.title)',
    'field within': 'let o0 = Outer { card: Card { title: X }, n: 1 }; size(o0.card.title)',
    'element': 'var l0 = [Card {}, Card {}]; l0[1].title = X; size(l0[1].title)',
    'element of a Vec': 'var l0: Vec<Card> = [Card {}]; l0[0].title = X; size(l0[0].title)',
    'pushed': 'var l0: Vec<Card> = []; l0.push(Card { title: X }); size(l0[0].title)',
    'each of a Vec': 'var l0: Vec<Card> = [Card {}]; for mut c0 in mut l0 { c0.title = X }; size(l0[0].title)',
    'option': 'let c0 = Perhaps { title: Some(X) }; let Some(a0) = c0.title else { return 0 }; size(a0)',
    'option assigned': 'var c0 = Perhaps {}; c0.title = Some(X); let Some(a0) = c0.title else { return 0 }; size(a0)',
    'option changed inside': 'var c0 = Perhaps { title: Some(LIT) }; if c0.title is Some(mut a0) { a0 = X }; 1',
    'changed by a pattern': 'var c0 = Card {}; match mut c0 { Card { title: mut a0, .. } => { a0 = X } }; size(c0.title)',
    'swapped': 'var c0 = Card {}; var s0: T = X; swap(mut c0.title, mut s0); size(c0.title)',
    'replaced': 'var c0 = Card {}; let s0: T = X; let old = replace(mut c0.title, s0); size(old)',
    'set by another': 'var c0 = Card {}; let s0: T = X; set(mut c0.title, s0); size(c0.title)',
    'named place': 'var c0 = Card {}; { let r0 = mut c0.title; r0 = X }; size(c0.title)',
    'closure': 'var c0 = Card {}; let f0 = || { c0.title = X }; f0(); size(c0.title)',
    'made by a closure': 'let f0 = || Card { title: X }; size(f0().title)',
    'generic': 'let c0 = Named { title: X, other: "v" }; size(c0.title)',
    'generic owned': 'let c0 = Named<String> { title: X, other: "v".to_string() }; size(c0.title)',
    'rest': 'let c0 = Card { title: X, ..TABLE[0] }; size(c0.title)',
    'two views': 'let c0 = Both { title: X, beside: LIT }; size(c0.title)',
    'tuple assigned': 'var c0 = Card {}; var k0 = 0u64; (c0.title, k0) = (X, 2); size(c0.title) + k0',
    'cell': 'let c0 = Ref.new(Card {}); c0.title = X; size(c0.title)',
    'cell of cards': 'let c0 = Ref.new(Card { title: X }); size(c0.title)',
    'lock': 'let l0 = Lock.new(Card {}); l0.change(|mut c0| { c0.title = X }); l0.change(|mut c0| size(c0.title))',
    'channel': 'let l0: Channel<Card> = Channel.new(2); l0.send(Card { title: X }) else {}; let Some(c0) = (l0.receive() else { None }) else { return 0 }; size(c0.title)',
    'boxed': 'let a0: any Owned = Card { title: X }; 1',
    'task': 'let k0 = Io.spawn(|| { let c0 = Card { title: X }; size(c0.title) }); Io.wait(move k0)',
    'returned': 'let f0 = |v0: T| Card { title: v0 }; let v0: T = X; size(f0(v0).title)',
    'const wrapped': 'let l0 = [Card { title: X }, TABLE[0]]; size(l0[0].title)',
    'constructor by its type': 'let f0: move fn(T) -> Tag = move |v0| Tag(v0); size(f0(X).0)',
    'call': 'let c0 = card(X); size(c0.title)',
    'call by name': 'let c0 = carded(title: X, n: 1); size(c0.title) + c0.n',
    'call with an option': 'let c0 = carded(1, note: Some(X)); size(c0.title)',
    'call of a method': 'let c0 = Card {}.with(X); size(c0.title)',
    'call by the type': 'let c0 = Card.make(X); size(c0.title)',
    'call of a generic': 'let c0 = mapped("v", X); size(c0.title)',
    'call that moves': 'let c0 = moved(X); size(c0.title)',
    'call handed on': 'let c0 = passed(X); size(c0.title)',
    'call that gives it back': 'let c0 = Card { title: itself(X) }; size(c0.title)',
    'call of an iterator': 'var c0 = Card {}; for k0 in each(X) { c0 = k0 }; size(c0.title)',
    'call of a trait': 'let p0 = Plain { at: LIT }; let c0 = p0.titled(X); size(c0.title)',
    'call by a bound': 'let c0 = by(Plain { at: LIT }, X); size(c0.title)',
    'call of any': 'let a0: any Titles = Plain { at: LIT }; let c0 = a0.titled(X); size(c0.title)',
    'call of any that asks less': 'let a0: any Titles = Plain { at: LIT }; a0.less(X)',
    'call of a service': 'provide Makes = Maker { k: 1 }; let c0 = Makes.make(X); size(c0.title)',
    'call of a name': 'let f0 = card; let c0 = f0(X); size(c0.title)',
    'call of an address': 'let f0: static fn(T from ()) -> Card = card; let c0 = f0(X); size(c0.title)',
    'call of a field': 'let h0 = Holds { f: card, l: [] }; let c0 = h0.f(X); size(c0.title)',
    'call of a listed one': 'let h0 = Holds { f: card, l: [plainly, card] }; let c0 = h0.l[n as usize % 2](X); size(c0.title)',
    'call of a list': 'let l0: [static fn(T from ()) -> Card] = [card, plainly]; let c0 = l0[0](X); size(c0.title)',
    'call of a boxed closure': 'let f0: move fn(T from ()) -> Card = move |v0| card(v0); let c0 = f0(X); size(c0.title)',
    'call of a closure that says it': 'let f0 = |v0: T from ()| Card { title: v0 }; let c0 = f0(X); size(c0.title)',
    'call with a callback': 'let c0 = on(card, X); size(c0.title)',
    'call with a closure': 'let c0 = on(|v0| Card { title: v0 }, X); size(c0.title)',
    'call with a closure that says it': 'let c0 = on(|v0: T from ()| card(v0), X); size(c0.title)',
    'call with one that asks less': 'let c0 = on(plainly, X); size(c0.title)',
    'call in a closure': 'let f0 = || card(X); let c0 = f0(); size(c0.title)',
    'call in a loop': 'var c0 = Card {}; for i0 in 0..2 { c0 = card(X) }; size(c0.title)',
    'call in a task': 'let k0 = Io.spawn(|| { let c0 = card(X); size(c0.title) }); Io.wait(move k0)',
    'callback for any text': 'let v0: T = X; let c0 = apply(card, v0); size(c0.title)',
    'closure for any text': 'let v0: T = X; let c0 = apply(|v0: T from ()| card(v0), v0); size(c0.title)',
    'named closure for any text': 'let f0 = |v0: T from ()| card(v0); let c0 = apply(f0, X); size(c0.title)',
    'name for any text': 'let f0 = card; let c0 = apply(f0, X); size(c0.title)',
    'call by map': 'let v0: T = X; let c0: Vec<Card> = [v0].iter().map(card).collect(); size(c0[0].title)',
    'call by the map of an option': 'let v0: T = X; let Some(c0) = Some(v0).map(card) else { return 0 }; size(c0.title)',
    'address that does not say it': 'let f0: static fn(T) -> Card = card; let c0 = f0(X); size(c0.title)',
    'name put into a plain address': 'let f0 = card; let g0: static fn(T) -> Card = f0; let c0 = g0(X); size(c0.title)',
    'boxed closure that does not say it': 'let f0: move fn(T) -> Card = move |v0| card(v0); let c0 = f0(X); size(c0.title)',
    'boxed closure that says it alone': 'let f0: move fn(T) -> Card = move |v0: T from ()| card(v0); let c0 = f0(X); size(c0.title)',
    'plain list of functions': 'let l0: [static fn(T) -> Card] = [plainly, card]; let c0 = l0[1](X); size(c0.title)',
    'given to the maker of a text': 'let s0: T = X; let c0 = makes(|m0| Card { title: s0 }); size(c0.title)',
    'given by a closure': 'let c0 = Card { title: { let g0 = || X; g0() } }; size(c0.title)',
}
NEVER = {'option changed inside', 'changed by a pattern', 'swapped', 'replaced', 'set by another', 'named place', 'returned', 'constructor by its type', 'closure for any text', 'named closure for any text', 'name for any text', 'address that does not say it', 'name put into a plain address', 'boxed closure that does not say it', 'boxed closure that says it alone', 'plain list of functions'}
INDIRECT = {'given to the maker of a text', 'name of the field', 'variant as a function', 'variant by map', 'option map', 'tuple assigned', 'given by a closure', 'callback for any text', 'call by map', 'call by the map of an option'}
WHOLE = {
    'constructor': 'fn make(t: T) -> Card { Card { title: t } }',
    'setter': 'fn put(mut c: Card, t: T) { c.title = t }',
    'method': 'impl Card { fn put(mut self, t: T) { self.title = t } }',
    'setter with from': 'fn put(mut c: Card from t, t: T) { c.title = t }',
    'result with from': 'fn make(t: T) -> Card from t { Card { title: t } }',
    'method of a trait': 'impl Renamed for Card { fn rename(mut self, to: T) { self.title = to } fn shown(self) -> String needs Alloc { "c" } }',
    'default that makes': 'fn made(n: u64) -> T needs Alloc { MADE; same(made) }\nstruct Late { title: T from () = made(1) }',
    'error': 'fn go(t: T) -> u64 fails Bad { fail Bad { title: t } }',
    'error said to come from nothing': 'fn go(t: T) -> u64 fails Bad from () { fail Bad { title: t } }',
    'iterator': 'fn all(t: T) -> Iter<Card> { yield Card { title: t } }',
    'items': 'fn all(l: [T]) -> Iter<Card> from l { for t in l { yield Card { title: t } } }',
    'callback given a text': 'fn go() -> Card needs Alloc { var c = Card {}; with_it(|m| { c.title = m }); c }',
    'service': 'fn go() -> Card needs Names { Card { title: Names.first() } }',
    'service assigned': 'fn go(mut c: Card) needs Names { c.title = Names.first() }',
    'generic option': 'fn go<V>(v: V, f: fn(V) -> T) -> Card { Card { title: f(v) } }',
    'field of a parameter': 'fn go(p: Plain) -> Card { Card { title: p.at } }',
    'field of self': 'impl Plain { fn go(self) -> Card { Card { title: self.at } } }',
    'moved field of self': 'impl Plain { fn go(move self) -> Card { Card { title: self.at } } }',
    'variant of a parameter': 'fn go(m: Option<T>) -> Mark { match m { Some(t) => Mark.One(t, 1), None => Mark.Three } }',
    'rest of another': 'fn go(b: Both, c: Card) -> Card { Card { title: b.beside, ..c } }',
    'part of both': 'fn go(b: Both) -> Both from b { Both { title: b.beside, beside: b.title } }',
    'cell given': 'fn go(c: Ref<Card>, t: T) { c.title = t }',
    'cell of texts': 'fn go(c: Ref<T>) -> Card { Card { title: c.get() } }',
    'constructor for a made text': 'fn go() -> Tag needs Alloc { makes(Tag) }',
    'closure for a made text': 'fn go() -> Card needs Alloc { makes(|m| Card { title: m }) }',
    'constructor for each item': 'fn go(l: [T]) -> Vec<Tag> needs Alloc { l.iter().map(Tag).collect() }',
    'closure for each item': 'fn go(l: [T]) -> Vec<Card> needs Alloc { l.iter().map(|t| Card { title: t }).collect() }',
    'pattern of another': 'fn go(b: Both) -> Card { let Both { title, beside } = b; Card { title: beside } }',
    'either part': 'fn go(b: Both, w: bool) -> Card { Card { title: if w { b.title } else { b.beside } } }',
    'trait with a body': 'trait Turns { fn text(self) -> T from self; fn card(self) -> Card { Card { title: self.text() } } }',
    'recursion': 'fn go(t: T, n: u64) -> Card { if n > 0 { go(t, n - 1) } else { Card { title: t } } }',
    'converted error': 'impl From<Plain> for Bad { fn from(move p: Plain) -> Bad { Bad { title: p.at } } }',
    'clone of a text': 'fn go(t: T) -> Card needs Alloc { Card { title: t.clone() } }',
    'clone of a made text': 'fn go() -> Card needs Alloc { MADE; Card { title: made.clone() } }',
    'clone of an option': 'fn go(t: Option<T>) -> Perhaps needs Alloc { Perhaps { title: t.clone() } }',
    'clone of a pair': 'fn go(b: Both) -> Card needs Alloc { let (_, k) = (1, b.beside).clone(); Card { title: k } }',
    'thread': 'fn go(t: T) { threads(|mut all| { all.start(|| { let c = Card { title: t } }) }) }',
    'handler': 'struct H { title: T from () }\nimpl Names for H { fn first(self) -> T { self.title } }\nfn go(t: T) -> u64 { provide Names = H { title: t }; size(Names.first()) }',
    'call with a parameter': 'fn go(t: T) -> Card { card(t) }',
    'call with a field': 'fn go(b: Both) -> Card { card(b.beside) }',
    'call with a moved field': 'fn go(move b: Both) -> Card { moved(b.beside) }',
    'call with what a service gives': 'fn go() -> Card needs Names { card(Names.first()) }',
    'call with an item': 'fn go(l: [T]) -> Vec<Card> needs Alloc { l.iter().map(|t| card(t)).collect() }',
    'call for each item': 'fn go(l: [T]) -> Vec<Card> needs Alloc { l.iter().map(card).collect() }',
    'call with an option': 'fn go(t: Option<T>) -> Card { carded(1, note: t) }',
    'call for a made text': 'fn go() -> Card needs Alloc { makes(card) }',
    'trait that does not say it': 'trait Quiet { fn quiet(self, t: T) -> Card }\nimpl Quiet for Plain { fn quiet(self, t: T from ()) -> Card { card(t) } }',
    'service that does not say it': 'service Quiet { fn quiet(t: T) -> Card }\nimpl Quiet for Maker { fn quiet(self, t: T from ()) -> Card { card(t) } }',
    'trait of any type': 'trait Quiet<V> { fn quiet(self, t: V) -> Card }\nimpl Quiet<T> for Plain { fn quiet(self, t: T from ()) -> Card { card(t) } }',
    'impl that does not say it': 'struct Other { k: u64 }\nimpl Titles for Other { fn titled(self, t: T) -> Card { card(t) } fn less(self, t: T) -> u64 { 1 } }',
    'service whose handler does not say it': 'struct Other { k: u64 }\nimpl Makes for Other { fn make(self, t: T) -> Card { card(t) } }',
    'trait with a body that calls': 'trait Turns { fn text(self) -> T from self; fn card(self) -> Card { card(self.text()) } }',
    'bound for a parameter': 'fn go<V: Titles>(v: V, t: T) -> Card { v.titled(t) }',
    'any for a parameter': 'fn go(v: any Titles, t: T) -> Card { v.titled(t) }',
    'concrete that asks': 'fn go(t: T) -> Card { Plain { at: t }.titled(t) }',
    'callback for a parameter': 'fn go(f: fn(T from ()) -> Card, t: T) -> Card { f(t) }',
    'callback handed on': 'fn go(f: fn(T from ()) -> Card, t: T) -> Card { apply(f, t) }',
    'boxed callback handed on': 'fn go(f: move fn(T from ()) -> Card, t: T) -> Card { apply(f, t) }',
    'address handed on': 'fn go(f: static fn(T from ()) -> Card, t: T) -> Card { apply(f, t) }',
    'address given out': 'fn go() -> static fn(T) -> Card { card }',
    'address of a parameter given out': 'fn go(f: static fn(T from ()) -> Card) -> static fn(T) -> Card { f }',
    'address in a plain field': 'struct Loose { f: static fn(T) -> Card }\nfn go() -> Loose { Loose { f: card } }',
    'address in a plain table': 'const LOOSE: [static fn(T) -> Card] = [plainly, card]',
    'address by a variant': 'enum Way { By(static fn(T) -> Card), No }\nfn go() -> Way { Way.By(card) }',
    'closure in a plain field': 'struct Loose { f: move fn(T) -> Card }\nfn go() -> Loose needs Alloc { Loose { f: move |t: T from ()| card(t) } }',
    'closure that captures': 'fn go(t: T) -> Card { let f = || card(t); f() }',
    'thread that calls': 'fn go(t: T) { threads(|mut all| { all.start(|| { let c = card(t) }) }) }',
    'recursion that calls': 'fn go(t: T, n: u64) -> Card { if n > 0 { go(t, n - 1) } else { card(t) } }',
    'recursion that asks': 'fn go(t: T from (), s: T, n: u64) -> Card { if n > 0 { go(s, t, n - 1) } else { card(t) } }',
    'parameter that is set': 'fn go(move t: T from (), s: T) -> Card { t = s; card(t) }',
    'default that makes one': 'fn made(n: u64) -> T needs Alloc { MADE; same(made) }\nfn late(t: T from () = made(1)) -> Card { card(t) }',
    'mut parameter': 'fn go(mut t: T from ()) -> Card { card(t) }',
    'handler that is set': 'struct H { title: T from () }\nimpl Names for H { fn first(self) -> T { self.title } }\nfn go(mut h: H, t: T) { h.title = t }',
}
RIGHT = {
    'result from nothing': 'fn go(c: Card) -> T from () { c.title }',
    'result of a table': 'fn go(i: usize) -> T from () { TABLE[i].title }',
    'result of a view': 'fn go(c: view Card) -> T from () { c.title }',
    'result by pattern': 'fn go(c: Card) -> T from () { let Card { title, .. } = c; title }',
    'result of a variant': 'fn go(m: Mark) -> T from () { match m { One(a, _) => a, Two { title } => title, Three => FIXED } }',
    'result of an option': 'fn go(p: Perhaps) -> T from () { p.title else { FIXED } }',
    'result of a list': 'fn go(l: [Card]) -> T from () { var s: T = FIXED; for c in l { s = c.title }; s }',
    'after the owner ended': 'fn go(n: u64) -> T needs Alloc { let l = [Card { title: LIT, n }].to_vec(); l[0].title }',
    'after a change': 'fn go() -> u64 { var c = Card { title: LIT }; let t = c.title; c.title = FIXED; c.n = 2; size(t) + size(c.title) }',
    'kept by a task': 'fn go(move c: Card) -> u64 needs Io { let k = Io.spawn(move || size(c.title)); Io.wait(move k) }',
    'boxed': 'trait Kept: Owned { fn n(self) -> u64 }\nimpl Kept for Card { fn n(self) -> u64 { size(self.title) } }\nimpl Kept for Mark { fn n(self) -> u64 { 1 } }\nfn go(move c: Card) -> any Kept needs Alloc { c }',
    'owned bound': 'fn keeps<V: Owned>(move v: V) -> V { v }\nfn go(move c: Card, move m: Mark, move p: Perhaps, move t: Tag) { keeps(c); keeps(m); keeps(p); keeps(t); keeps(TABLE[0]) }',
    'generic owned': 'fn keeps<V: Owned>(move v: V) -> V { v }\nfn go() -> u64 needs Alloc { let c = keeps(Named { title: LIT, other: "a".to_string() }); size(c.title) }',
    'channel': 'fn go(l: Channel<Card>, i: usize) needs Io { l.send(TABLE[i]) else {} }',
    'cell of the caller': 'fn go(c: Ref<Card>) { c.set(Card { title: LIT }); c.title = FIXED }',
    'copies': 'fn go(c: Card) -> (Card, Card) { (c, Card { n: 2, ..c }) }',
    'swapped wholes': 'fn go(mut a: Card, mut b: Card) { swap(mut a, mut b) }',
    'rest of both': 'fn go(b: Both) -> Both from () { Both { beside: FIXED, ..b } }',
    'pattern of both': 'fn go(b: Both) -> Card { let Both { title, beside } = b; Card { title } }',
    'constructor for each item': 'fn go() -> Vec<Tag> needs Alloc { [FIXED, lasting()].iter().map(Tag).collect() }',
    'closure for each card': 'fn go(l: [Card]) -> Vec<Tag> needs Alloc { l.iter().map(|c| Tag(c.title)).collect() }',
    'sent through a cell': 'fn go(c: Ref<Card>, d: Ref<Card>) { c.title = d.title; c.set(d.get()) }',
    'cloned': '@derive(Clone, Debug)\nstruct Copied { title: T from (), at: Option<T> from (), n: u64 }\n@derive(Clone)\nenum Kinds { A(T from ()), B { t: T from () } }\nfn go(c: Copied, k: Kinds) -> (Copied, Kinds) needs Alloc { (c.clone(), k.clone()) }',
    'filled by a clone': 'fn go(c: Card) -> Card needs Alloc { Card { title: c.title.clone() } }',
    'given on': 'fn go(t: T from ()) -> Card { card(t) }',
    'given out': 'fn go(t: T from ()) -> T from () { t }',
    'given out as part': 'fn go(t: T from ()) -> (T, u64) from () { (PART(t), 1) }',
    'given to a cell': 'fn go(c: Ref<Card>, d: Ref<T>, t: T from ()) { c.title = t; d.set(t) }',
    'given to a mut': 'fn go(mut c: Card, t: T from ()) { c.title = t }',
    'given to a list': 'fn go(mut l: Vec<T>, t: T from ()) needs Alloc { l.push(t) }',
    'given to a channel': 'fn go(l: Channel<Card>, t: T from ()) needs Io { l.send(card(t)) else {} }',
    'given to a task': 'fn go(t: T from ()) -> u64 needs Io { let k = Io.spawn(move || size(t)); Io.wait(move k) }',
    'given to a closure': 'fn go(t: T from ()) -> (move fn() -> T from ()) needs Alloc { move || t }',
    'given through a function': 'fn go(t: T from ()) -> Card { card(same(t)) }',
    'option of a parameter': 'fn go(t: Option<T> from ()) -> Card { match t { Some(x) => card(x), None => Card {} } }',
    'part of a parameter': 'fn go(t: T from ()) -> Card { let p = PART(t); card(p) }',
    'either of two': 'fn go(a: T from (), b: T from (), n: u64) -> Card { card(if n > 1 { a } else { b }) }',
    'plain beside it': 'fn go(a: T from (), b: T) -> Card { Card { title: a, n: size(b) } }',
    'asks less': 'fn go(t: T) -> u64 { Plain { at: t }.less(t) }',
    'asks less by an address': 'fn go(t: T from ()) -> Card { let f: static fn(T from ()) -> Card = plainly; f(t) }',
    'callbacks handed on': 'fn go(f: fn(T from ()) -> Card, t: T from ()) -> Card { on(f, t) }',
    'callbacks of any text': 'fn go(f: fn(T) -> Card, t: T from ()) -> Card { on(f, t) }',
    'table of functions': 'const ALL: [static fn(T from ()) -> Card] = [card, plainly]\nfn go(t: T from (), i: usize) -> Card { ALL[i](t) }',
    'kept until the end': 'fn go(t: T from ()) -> Vec<Card> needs Alloc { var l: Vec<Card> = []; { let c = card(t); l.push(c) }; l }',
    'variants of a parameter': 'fn go(t: T from ()) -> Mark { Mark.Two { title: t } }',
    'error from a parameter': 'fn go(t: T from ()) -> u64 fails Bad from () { fail Bad { title: t } }',
    'whole set': 'fn go(mut a: Card, b: Card) { a = b; a = Card { title: b.title, n: 1 } }',
}


def filled(text, kind):
    k = KINDS[kind]
    for _ in range(3):
        text = re.sub(r'PART\((\w+)\)', lambda m: k['PART'].format(m[1]), text)
        for name in ('MADE', 'LIT', 'SUM'):
            text = re.sub(rf'\b{name}\b', lambda _: k[name], text)
    text = re.sub(r'(?<!Fixed)\bT\b', lambda _: k['T'], text)
    return re.sub(r'(= |: )([DF])\b(?=[ ,}\n])', lambda m: m[1] + k[m[2]], text)


def program(kind, items, first='', way='', x=''):
    body = f"{first}\n    {way.replace('X', x)}" if way else '0'
    own = {'str': 'fn own_of(t: str) -> String needs Alloc { t.to_string() }', 'list': 'fn own_of(t: [u64]) -> Vec<u64> needs Alloc { t.to_vec() }', 'names': 'fn own_of(t: [str]) -> Vec<str> from t needs Alloc { t.to_vec() }'}[kind]
    given = {'str': '"given {1 + 1}"', 'list': '[1u64, 2, 3].to_vec()', 'names': '["a", "b", "c"].to_vec()'}[kind]
    return filled(f'''{HEAD}{own}
{items}
fn work(t: T, n: u64, s0: str) -> u64 needs Alloc, Io, Out {{
    {body}
}}
fn main() needs Out, Io, Alloc {{
    let g = {given}
    Out.println("{{work(g, 3, "s")}}")
}}
''', kind)


def cases():
    for kind in KINDS:
        short = {**SHORT, **{'str': OF_TEXT, 'list': OF_LIST, 'names': OF_NAMES}[kind]}
        for (of, source), refused in [(x, True) for x in short.items()] + [(x, False) for x in LONG.items()]:
            for way, text in WAYS.items():
                if kind != 'str' and not refused and 'LIT' in source[1] and way in INDIRECT:
                    continue
                yield (kind, way, of, refused or way in NEVER), program(kind, '', source[0], text, source[1])
        for name, items in WHOLE.items():
            yield (kind, name, 'items', True), program(kind, items)
        for name, items in RIGHT.items():
            yield (kind, name, 'right items', False), program(kind, items)


def ask(f, text, *how):
    f.write_text(text)
    q = subprocess.run([NEW, *how, str(f)], capture_output=True, text=True, timeout=60)
    return q.returncode, q.stdout, q.stderr


def judge(case):
    i, ((kind, way, of, refused), text) = case
    f = D / f'c{i}.dream'
    code, out, err = ask(f, text, 'check' if refused else 'run')
    codes = sorted(set(re.findall(r'error (E\d+)', err)))
    told = 'is written in the program, and this may' in err or 'its field says `from ()`' in err
    if refused:
        if not codes:
            return 'ACCEPTED', case, err
        if told:
            return 'refused', case, ''
        plain = ask(f, text.replace(' from ()', '') if 'from () {' not in text.split('fn own_of')[1] else text, 'check')
        return ('refused by another rule ' if not plain[0] else 'no such program ') + ' '.join(codes), case, err
    if not codes and code == 0:
        plain = ask(f.with_suffix('.plain.dream'), re.sub(r'(-> [^\n(){]+)? from \(\)', lambda m: m[0] if m[1] else '', text), 'run')
        fast = ask(f, text, 'run', '-O')
        if (fast[0], fast[1]) != (code, out) or not plain[0] and plain[1] != out:
            return 'DIFFERS', case, f'{out!r} {plain[1]!r} {fast[:2]!r}'
        return 'accepted', case, ''
    if codes and told:
        return 'WRONGLY REFUSED', case, err
    if not codes:
        return 'STOPPED', case, err
    return 'no such program ' + ' '.join(codes), case, err


def main():
    D.mkdir(exist_ok=True)
    only = sys.argv[1:]
    all_ = [c for c in enumerate(cases()) if not only or all(o in c[1][0] for o in only)]
    found, shown = collections.Counter(), collections.defaultdict(list)
    with cf.ThreadPoolExecutor(JOBS) as pool:
        for what, (i, (name, _)), err in pool.map(judge, all_):
            found[what] += 1
            shown[what].append((name, i, err))
    for what, n in sorted(found.items()):
        print(f'{n:6} {what}')
    for what, l in shown.items():
        if what in ('refused', 'accepted'):
            continue
        by_way = collections.Counter(x[0][1] for x in l), collections.Counter(x[0][2] for x in l)
        print(f'\n{what}\n  ways {dict(by_way[0].most_common(12))}\n  of   {dict(by_way[1].most_common(12))}')
        for name, i, err in l[:int(os.environ.get('SHOW') or 3)]:
            print(f'  {name} {D}/c{i}.dream', *err.splitlines()[:3], sep='\n    ')
    return bool(found['ACCEPTED'] or found['DIFFERS'] or found['WRONGLY REFUSED'] or found['STOPPED'])


if __name__ == '__main__':
    sys.exit(main())
