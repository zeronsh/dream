import collections, concurrent.futures as cf, os, pathlib, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
OLD = os.environ.get('OLD')
D = pathlib.Path(tempfile.gettempdir()) / 'made_by_callbacks'
HEAD = '''use std.refs.Ref
use std.alloc.Heap
struct P { t: String, n: u64 }
struct V { at: str }
trait Text { fn whole(self) -> str from self }
impl Text for String { fn whole(self) -> str from self { self } }
fn made(t: str, n: u64) -> String needs Alloc { "<{t} {n}>" }
fn mk(t: str) -> Vec<String> needs Alloc { [made(t, 1), made(t, 22), made(t, 333)] }
fn ps(t: str) -> Vec<P> needs Alloc { [P { t: made(t, 1), n: 1 }, P { t: made(t, 22), n: 2 }] }
fn pick(a: String, y: str) -> str from y { if a.len > 0 { y } else { y } }
fn both(a: String, y: str) -> str { if a.len > 5 { a } else { y } }
fn same<X>(x: X) -> X { x }
fn cut(x: str) -> str from x { x[1..] }
fn turn<T, U>(l: [T], f: fn(view T) -> U) -> Vec<U> needs Alloc { var out: Vec<U> = []; for x in l { out.push(f(x)) }; out }
fn once_<T, U>(l: [T], f: once fn(view T) -> U) -> U { f(l[0]) }
fn first_<T, U>(l: [T], move start: U, f: fn(view T, move U) -> U) -> U { var u = move start; for x in l { u = f(x, move u) }; u }
fn two<T, U>(l: [T], f: fn(view T) -> U, g: fn(U) -> bool, h: fn(view T) -> U) -> U { let u = f(l[0]); if g(u) { u } else { h(l[1]) } }
fn over<T, S, U>(l: [T], s: fn(view T) -> S, f: fn(S) -> U) -> U { f(s(l[0])) }
fn opt<T, U>(l: [T], f: fn(view T) -> Option<U>) -> Option<U> { for x in l { if f(x) is Some(u) { return Some(move u) } }; None }
fn pairs<T, U, W>(l: [T], f: fn(view T) -> U, g: fn(view T) -> W) -> (U, W) { (f(l[0]), g(l[0])) }
fn yields<T, U>(l: [T], f: fn(view T) -> U) -> Iter<U> { for x in l { yield f(x) } }
fn yields_too<T, U>(l: [T], move start: U, f: fn(view T) -> U) -> Iter<U> { yield move start; for x in l { yield f(x) } }
fn fills<T, U>(l: [T], move start: U, f: fn(mut U, view T)) -> U { var u = move start; for x in l { f(mut u, x) }; u }
fn puts<T, U>(l: [T], mut out: Vec<U>, f: fn(view T) -> U) needs Alloc { for x in l { out.push(f(x)) } }
fn puts_back<T, U>(l: [T], mut out: Vec<U>, f: fn(view T) -> U) -> Option<U> needs Alloc { for x in l { out.push(f(x)) }; out.pop() }
fn says<U>(l: [String], f: fn(str) -> U) -> U { f(l[0]) }
fn own_text<U>(f: fn(str) -> U) -> U needs Alloc { let t = made("own", 1); f(t) }
fn boxed<T, U>(l: [T], f: move fn(view T) -> U) -> U { f(l[0]) }
fn deeper<T, U>(l: [T], f: fn(view T) -> U) -> U { once_(l, |x| f(x)) }
fn again<T, U>(l: [T], n: u64, f: fn(view T) -> U) -> U { if n == 0 { f(l[0]) } else { again(l, n - 1, f) } }
struct Holder<T> { l: Vec<T> }
impl<T> Holder<T> {
    fn each<U>(self, f: fn(view T) -> U) -> Vec<U> needs Alloc { var out: Vec<U> = []; for x in self.l { out.push(f(x)) }; out }
    fn one<U>(self, f: fn(view T) -> U) -> U { f(self.l[0]) }
}
fn one(y: str) -> Iter<str> { yield y }
fn first_of<T, U, I: Iter<U>>(l: [T], f: fn(view T) -> I) -> Option<U> { for x in l { for y in f(x) { return Some(move y) } }; None }
fn each_of<T, U, I: Iter<U>>(l: [T], f: fn(view T) -> I) -> Iter<U> { for x in l { for y in f(x) { yield y } } }
fn put_all<T, U, I: Iter<U>>(l: [T], mut out: Vec<U>, f: fn(view T) -> I) needs Alloc { for x in l { for y in f(x) { out.push(move y) } } }
fn show(t: str) needs Out { Out.println("[{t}]") }
'''
LISTS = {'literal': ('', '[made(y, 1), made(y, 22), made(y, 333)]'), 'temporary': ('', 'mk(y)'), 'named': ('let l = mk(y)', 'l'), 'array': ('let l = [made(y, 1), made(y, 22)]', 'l'), 'of a Heap': ('provide Alloc = Heap {}\n    let l = mk(y)', 'l'), 'records': ('let l = ps(y)', 'l')}
FORMS = {
    'map last': 'L.iter().map(F).last() else { "" }',
    'map next': 'L.iter().map(F).next() else { "" }',
    'map loop': '{ var r = ""; for x in L.iter().map(F) { r = x }; r }',
    'map collect': '{ let v: Vec<str> = L.iter().map(F).collect(); v[v.len - 1] }',
    'map map': 'L.iter().map(F).map(|x| (x, 1)).map(|p| p.0).last() else { "" }',
    'map filter': 'L.iter().filter(|b| true).map(F).filter(|x| x.len < 900).last() else { "" }',
    'map max': 'L.iter().map(F).max() else { "" }',
    'map fold': 'L.iter().map(F).fold("", |a, x| x)',
    'map named': '{ let i = L.iter().map(F); i.last() else { "" } }',
    'map enumerate': '{ let Some((_, x)) = L.iter().map(F).enumerate().last() else { return "" }; x }',
    'map pairs': '{ let Some((x, _)) = L.iter().map(F).map(|x| (x, x)).last() else { return "" }; x }',
    'map chain': 'L.iter().map(F).chain(["z"].iter().map(|z| "z").take(0)).last() else { "" }',
    'map rev': '{ let v: Vec<str> = L.iter().map(F).collect(); v.iter().last() else { "" } }',
    'filter_map': 'L.iter().filter_map(|b0| Some((F)(b0))).last() else { "" }',
    'flat_map': 'L.iter().flat_map(|b0| [(F)(b0)].to_vec().into_iter()).last() else { "" }',
    'fold': 'L.iter().fold("", |a0, b0| if a0.len > 900 { a0 } else { (F)(b0) })',
    'fold start': 'L.iter().fold(y, |a0, b0| if b0.len > 900 { (F)(b0) } else { a0 })',
    'scan': 'L.iter().scan(0u64, |mut s, b0| Some((F)(b0))).last() else { "" }',
    'scan state': 'L.iter().scan("", |mut s, b0| { s = (F)(b0); Some(s) }).last() else { "" }',
    'min_by_key': '{ let v: Vec<str> = L.iter().map(F).collect(); v.iter().min_by_key(|x| x.len) else { "" } }',
    'option map': '{ let l1 = L; l1.iter().next().map(F) else { "" } }',
    'option and_then': '{ let l1 = L; l1.iter().next().and_then(|b0| Some((F)(b0))) else { "" } }',
    'turn': '{ let v = turn(L, F); v[0] }',
    'once': 'once_(L, F)',
    'first': 'first_(L, "", |b0, u| if u.len > 900 { u } else { (F)(b0) })',
    'first keeps': 'first_(L, y, |b0, u| if u.len > 900 { (F)(b0) } else { u })',
    'two': 'two(L, F, |u| true, |b0| y)',
    'two second': 'two(L, |b0| y, |u| u.len > 900, F)',
    'over': 'over(L, |b0| b0, F)',
    'over first': 'over(L, F, |x| x)',
    'opt': 'opt(L, |b0| Some((F)(b0))) else { "" }',
    'pairs': 'pairs(L, F, |b0| 1).0',
    'pairs second': 'pairs(L, |b0| 1, F).1',
    'yields': 'yields(L, F).last() else { "" }',
    'yields too': 'yields_too(L, y, F).last() else { "" }',
    'fills': 'fills(L, "", |mut u, b0| { u = (F)(b0) })',
    'fills a record': 'fills(L, V { at: "" }, |mut u, b0| { u.at = (F)(b0) }).at',
    'puts': '{ var v: Vec<str> = []; puts(L, mut v, F); v[0] }',
    'puts back': '{ var v: Vec<str> = []; puts_back(L, mut v, F) else { "" } }',
    'boxed': 'boxed(L, move F)',
    'deeper': 'deeper(L, F)',
    'again': 'again(L, 2, F)',
    'method': '{ let h = Holder { l: M }; let v = h.each(F); v[0] }',
    'method one': '{ let h = Holder { l: M }; h.one(F) }',
    'says': 'says(L, F)',
    'own text': '{ let l1 = L; own_text(F) }',
    'record': 'over(L, |b0| V { at: (F)(b0) }, |v| v).at',
    'tuple': 'over(L, |b0| ((F)(b0), 1), |v| v).0',
    'option result': 'over(L, |b0| Some((F)(b0)), |v| v) else { "" }',
    'list result': 'once_(L, |b0| [(F)(b0)].to_vec())[0]',
    'cell result': 'once_(L, |b0| Ref.new((F)(b0))).get()',
    'first of': 'first_of(L, |b0| [(F)(b0)].to_vec().into_iter()) else { "" }',
    'each of': 'each_of(L, |b0| one((F)(b0))).last() else { "" }',
    'each of lists': 'each_of(L, |b0| [(F)(b0)].to_vec().into_iter()).last() else { "" }',
    'put all': '{ var v: Vec<str> = []; put_all(L, mut v, |b0| one((F)(b0))); v[0] }',
    'closure result': '{ let g = turn(L, F); let h = || g[0]; h() }',
}
SHORT = {
    'item': '|b| T',
    'part': '|b| T[1..]',
    'cut': '|b| cut(T)',
    'if': '|b| if T.len > 3 { T } else { y }',
    'else': '|b| if T.len > 900 { y } else { T }',
    'match': '|b| match T.len { 0 => y, _ => T }',
    'let': '|b| { let k = T; k }',
    'block': '|b| { let k = y; if k.len > 900 { return k }; T }',
    'return': '|b| { if T.len > 0 { return T }; y }',
    'both': '|b| both(S, y)',
    'same': '|b| same(T)',
    'text': '|b| S.whole()',
    'closure': '|b| { let g = || T; g() }',
    'closure given': '|b| { let g = |x: str| x; g(T) }',
    'option': '|b| Some(T) else { y }',
    'tuple': '|b| (1, T).1',
    'record': '|b| V { at: T }.at',
    'list': '|b| [y, T][1]',
    'loop': '|b| { var k = y; for i in 0..2 { if i == 1 { k = T } }; k }',
    'kept before': '|b| { let o = kept; kept = T; o }',
    'kept': '|b| { kept = T; kept }',
    'kept list': '|b| { all.push(T); all[0] }',
    'kept cell': '|b| { cell.set(T); cell.get() }',
    'kept cell before': '|b| { let o = cell.get(); cell.set(T); o }',
    'inner chain': '|b| [T].iter().map(|x| x).last() else { y }',
    'inner chain made': '|b| ["k"].iter().map(|x| T).last() else { y }',
    'inner turn': '|b| { let v = turn(["k"], |x| T); v[0] }',
    'inner once': '|b| once_([1u8], |x| T)',
}
LONG = {
    'argument': '|b| y',
    'part': '|b| y[if y.len > 1 { 1 } else { 0 }..]',
    'literal': '|b| "lit"',
    'by length': '|b| if S.len > 5 { y } else { "short" }',
    'match': '|b| match S.len { 0 => "none", _ => y }',
    'pick': '|b| pick(S, y)',
    'let': '|b| { let k = T; if k.len > 5 { y } else { "k" } }',
    'return': '|b| { if S.len > 5 { return y }; "r" }',
    'same': '|b| same(y)',
    'closure': '|b| { let g = |n: usize| if n > 5 { y } else { "n" }; g(S.len) }',
    'loop': '|b| { var k = y; for i in 0..S.len { if i == 7 { k = "seven" } }; k }',
    'tuple': '|b| (T, y).1.len.max(1) is 1 else { y }',
    'number': '|b| { count += S.len as u64; if count > 9 { y } else { "few" } }',
    'kept': '|b| { let o = kept; kept = y; o }',
    'inner chain': '|b| [y].iter().map(|x| x).last() else { "" }',
    'inner chain of it': '|b| [T].iter().map(|x| y).last() else { "" }',
    'inner once': '|b| once_([1u8], |x| y)',
    'inner of it': '|b| once_([S.len], |x| y)',
}
LONG['tuple'] = '|b| { let k = (S.len, y); k.1 }'
RUNS_ONCE = {'option map', 'option and_then', 'once', 'over', 'over first', 'two', 'two second', 'pairs', 'pairs second', 'again', 'deeper', 'boxed', 'method one', 'says', 'own text', 'record', 'tuple', 'option result', 'list result', 'cell result'}


def program(list_, form, closure, block, copied=False):
    let, l = LISTS[list_]
    of_records = list_ == 'records'
    f = closure.replace('S.whole()', 'b.t.whole()' if of_records else 'b.whole()')
    f = re.sub(r'\bT\b', 'b.t[..]' if of_records else 'b[..]', f)
    f = re.sub(r'\bS\b', 'b.t' if of_records else 'b', f)
    use = FORMS[form]
    use = use.replace('(F)(b0)', '{ let b = b0; %s }' % f[4:] if 'return' not in f else '(%s)(b0)' % f)
    use = re.sub(r'\bF\b', lambda _: f, use)
    use = re.sub(r'\bL\b', lambda _: l, use)
    use = re.sub(r'\bM\b', lambda _: l if l != 'l' else 'mk(y)' if list_ == 'array' else 'move l', use)
    kept = [x for x, w in [('var kept = ""', 'kept'), ('var all: Vec<str> = []', 'all'), ('let cell = Ref.new("")', 'cell'), ('var count = 0u64', 'count')] if re.search(rf'\b{w}\b', f)]
    names = '\n    '.join(kept + [let] * bool(let))
    if block:
        return f'''{HEAD}fn work(y: str) -> usize needs Alloc, Out {{
    {chr(10).join(kept)}
    let t = {{
        {let}
        {'let r = ' * copied}{use}
        {'r.to_string()' * copied}
    }}
    let other = [mk("zz"), mk("zzz"), mk("zzzz")]
    show(t)
    t.len + other.len
}}
fn main() needs Alloc, Out {{
    provide Alloc = Heap {{}}
    work("why")
}}
'''.replace('return ""', 'return 0')
    return f'''{HEAD}fn work(y: str) -> str from y needs Alloc {{
    {names}
    {use}
}}
fn main() needs Alloc, Out {{ let own = made("a", 5); show(work(own)); show(work("why")) }}
'''


def cases():
    for block in (False, True):
        for l in LISTS:
            for form in FORMS:
                for wrong, all_ in ((True, SHORT), (False, LONG)):
                    for name, c in all_.items():
                        if wrong and (form == 'fold start' or form in RUNS_ONCE and 'before' in name):
                            continue
                        yield (wrong, form, name, l, 'block' if block else 'result'), program(l, form, c, block)


def ask(dream, f, *how):
    q = subprocess.run([dream, *how, str(f)], capture_output=True, text=True, timeout=60)
    return q.returncode, q.stdout, q.stderr


def judge(case):
    i, ((wrong, *name), text) = case
    f = D / f'c{i}.dream'
    f.write_text(text)
    code, out, err = ask(NEW, f, 'check')
    codes = re.findall(r'error (E\d+): (.*)', err)
    before = ask(OLD, f, 'check')[0] == 0 if OLD else None
    if codes:
        is_borrow = codes[0][0].startswith('E05')
        what = ('wrong refused' if wrong else 'RIGHT REFUSED NOW' if before else 'right refused') if is_borrow else 'no program'
        return what, case, codes[0]
    is_kept_alive = name[3] == 'block' and not LISTS[name[2]][0]
    if wrong and not is_kept_alive:
        return 'WRONG ACCEPTED' + (' BEFORE TOO' if before else ''), case, ('', '')
    a, b = ask(NEW, f, 'run'), ask(NEW, f, 'run', '-O')
    if a[:2] != b[:2] or a[0]:
        return 'DIFFERS', case, ('', repr((a, b))[:300])
    if is_kept_alive:
        g = D / f'k{i}.dream'
        g.write_text(program(name[2], name[0], (SHORT if wrong else LONG)[name[1]], True, True))
        k = ask(NEW, g, 'run')
        g.unlink()
        if k[:2] != a[:2]:
            return 'DIFFERS FROM A COPY', case, ('', repr((a, k))[:300])
        if wrong:
            return 'lives on', case, ('', '')
    return 'right accepted' + (' only now' if before is False else ''), case, ('', '')


def main():
    D.mkdir(exist_ok=True)
    jobs = int(os.environ.get('JOBS') or 5)
    part, parts = (int(x) for x in (os.environ.get('PART') or '0/1').split('/'))
    only = sys.argv[1:]
    all_ = [c for c in enumerate(cases()) if c[0] % parts == part and (not only or all(o in c[1][0] for o in only))]
    found, shown = collections.Counter(), collections.defaultdict(list)
    with cf.ThreadPoolExecutor(jobs) as pool:
        for what, (i, (name, _)), why in pool.map(judge, all_):
            found[what] += 1
            shown[what].append((name, i, why))
    print(dict(found))
    for what, l in shown.items():
        if what in ('wrong refused',) or what.startswith('right accepted') or what == 'lives on':
            continue
        print(what, 'forms', dict(collections.Counter(x[0][1] for x in l).most_common(14)), 'closures', dict(collections.Counter(x[0][2] for x in l).most_common(14)), 'lists', dict(collections.Counter(x[0][3] for x in l)))
        for (code, said), n in collections.Counter((x[2][0], x[2][1][:110]) for x in l).most_common(8):
            print('   ', n, code, said, [D / f'c{x[1]}.dream' for x in l if x[2][0] == code and x[2][1][:110] == said][0].name)
    return any(k.isupper() for k in found)


if __name__ == '__main__':
    sys.exit(main())
