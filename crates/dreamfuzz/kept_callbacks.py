import collections, concurrent.futures as cf, itertools, os, pathlib, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
OLD = os.environ.get('OLD')
D = pathlib.Path(tempfile.gettempdir()) / 'kept_callbacks'
H='''use std.alloc.Heap
use std.refs.Ref
struct P { t: String }
struct W<U> { g: move fn(view String) -> U }
fn made(t: str, n: u64) -> String needs Alloc { "<{t} {n}>" }
fn mk(y: str) -> Vec<String> needs Alloc { [made(y, 1), made(y, 2)] }
'''
CAL={
 'item':('fn go<T, U>(l: [T], f: fn(view T) -> U) -> U { f(l[0]) }','go(l0, F)','view String'),
 'one':('fn go<T, U>(l: T, f: fn(view T) -> U) -> U { f(l) }','go(l0[0], F)','view String'),
 'own':('fn go<T: Clone, U>(l: [T], f: fn(view T) -> U) -> U needs Alloc { let x = l[0].clone(); f(x) }','go(l0, F)','view String'),
 'views':('fn go<T, U>(l: [T], f: fn(T) -> U) -> U { f(l[0]) }','go([l0[0][..]], F)','str'),
 'view of view':('fn go<T, U>(l: [T], f: fn(view T) -> U) -> U { f(l[0]) }','go([l0[0][..]], F)','view str'),
 'slices':('fn go<T, U>(l: [T], f: fn([T]) -> U) -> U { f(l) }','go(l0, F)','[String]'),
 'slices of views':('fn go<T, U>(l: [T], f: fn([T]) -> U) -> U { f(l) }','go([l0[0][..]], F)','[str]'),
 'str':('fn go<U>(l: [String], f: fn(str) -> U) -> U { f(l[0]) }','go(l0, F)','str'),
 'own str':('fn go<U>(l: [String], f: fn(str) -> U) -> U needs Alloc { let x = "{l[0]}k".to_string(); f(x) }','go(l0, F)','str'),
 'list':('fn go<T, U>(l: [T], f: fn(view T) -> U) -> Vec<U> needs Alloc { var o: Vec<U> = []; for x in l { o.push(f(x)) }; o }','go(l0, F)[0]','view String'),
 'moved':('fn go<T, U>(l: [T], move f: move fn(view T) -> U) -> U { f(l[0]) }','go(l0, move F)','view String'),
 'held':('fn go<T, U>(l: [T], move f: move fn(view T) -> U) -> Vec<move fn(view T) -> U> needs Alloc { [move f] }','{ let k = go(l0, move F); (k[0])(l0[0]) }','view String'),
 'passed on':('fn gi<T, U>(l: [T], f: fn(view T) -> U) -> U { f(l[0]) }\nfn go<T, U>(l: [T], f: fn(view T) -> U) -> U { gi(l, f) }','go(l0, F)','view String'),
 'two':('fn go<T, S, U>(l: [T], f: fn(view T) -> S, g: fn(S) -> U) -> U { g(f(l[0])) }','go(l0, F, |x| x)','view String'),
 'two views':('fn go<T, S, U>(l: [T], s: fn(view T) -> S, f: fn(S) -> U) -> U { f(s(l[0])) }','go([l0[0][..]], |x| *x, F)','str'),
 'two views named':('fn go<T, S, U>(l: [T], s: fn(T) -> S, f: fn(S) -> U) -> U { f(s(l[0])) }','{ let q = |x: str| x; go([l0[0][..]], q, F) }','str'),
 'map':('','l0.iter().map(F).last() else { "" }','view String'),
 'map named':('','{ let i = l0.iter().map(F); i.last() else { "" } }','view String'),
 'map views':('','l0.iter().map(|x| x[..]).map(F).last() else { "" }','str'),
 'opt':('','l0.iter().next().map(F) else { "" }','view String'),
 'opt views':('','Some(l0[0][..]).map(F) else { "" }','str'),
 'mut':('fn go<T, U>(l: [T], move u: U, f: fn(mut U, view T)) -> U { var u = move u; f(mut u, l[0]); u }','go(l0, "", G)','view String'),
 'mut own':('fn go<T: Clone, U>(l: [T], move u: U, f: fn(mut U, view T)) -> U needs Alloc { var u = move u; let x = l[0].clone(); f(mut u, x); u }','go(l0, "", G)','view String'),
 'mut views':('fn go<T, U>(l: [T], move u: U, f: fn(mut U, T)) -> U { var u = move u; f(mut u, l[0]); u }','go([l0[0][..]], "", G)','str'),
 'mut list':('fn go<T, U>(l: [T], f: fn(mut Vec<U>, view T)) -> Vec<U> needs Alloc { var u: Vec<U> = []; f(mut u, l[0]); u }','go(l0, GV)[0]','view String'),
 'mut concrete':('fn go<T>(l: [T], f: fn(mut str, view T)) -> str { var u = ""; f(mut u, l[0]); u }','go(l0, G)','view String'),
 'result':('fn go<T, U>(l: [T], f: fn(view T) -> Option<U>) -> Option<U> { f(l[0]) }','go(l0, FO) else { "" }','view String'),
 'method':('struct Q { n: u64 }\nimpl Q { fn go<T, U>(self, l: [T], f: fn(view T) -> U) -> U { f(l[0]) } }','(Q { n: 1 }).go(l0, F)','view String'),
 'trait':('trait Go { fn go<T, U>(self, l: [T], f: fn(view T) -> U) -> U }\nimpl Go for u64 { fn go<T, U>(self, l: [T], f: fn(view T) -> U) -> U { f(l[0]) } }\nfn go<X: Go, T, U>(x: X, l: [T], f: fn(view T) -> U) -> U { x.go(l, f) }','go(1u64, l0, F)','view String'),
 'trait direct':('trait Go { fn go<T, U>(self, l: [T], f: fn(view T) -> U) -> U }\nimpl Go for u64 { fn go<T, U>(self, l: [T], f: fn(view T) -> U) -> U { f(l[0]) } }','1u64.go(l0, F)','view String'),
 'concrete':('fn go<T>(l: [T], f: fn(view T) -> str) -> str { f(l[0]) }','go(l0, F)','view String'),
 'concrete own':('fn go<T: Clone>(l: [T], f: fn(view T) -> str) -> usize needs Alloc { let x = l[0].clone(); let r = f(x); r.len }','{ go(l0, F); "" }','view String'),
 'says':('fn go<T, U>(l: [T], f: fn(x: view T) -> U from x) -> U { f(l[0]) }','go(l0, F)','view String'),
 'struct':('fn go<T, U>(l: [T], w: K<T, U>) -> U { (w.g)(l[0]) }\nstruct K<T, U> { g: move fn(view T) -> U }','go(l0, K { g: move F })','view String'),
 'struct own':('fn go<T: Clone, U>(l: [T], w: K<T, U>) -> U needs Alloc { let x = l[0].clone(); (w.g)(x) }\nstruct K<T, U> { g: move fn(view T) -> U }','go(l0, K { g: move F })','view String'),
 'struct method':('struct K<T, U> { g: move fn(view T) -> U }\nimpl<T, U> K<T, U> { fn run(self, x: view T) -> U { (self.g)(x) } }','{ let k = K { g: move F }; k.run(l0[0]) }','view String'),
 'struct made':('struct K<T, U> { g: move fn(view T) -> U }\nfn go<T, U>(l: [T], f: fn() -> K<T, U>) -> U { let k = f(); (k.g)(l[0]) }','go(l0, || K { g: move F })','view String'),
 'struct from param':('struct K<T, U> { g: move fn(view T) -> U }\nfn go<T, U>(l: [T], move f: move fn(view T) -> U) -> U { let k = K { g: move f }; (k.g)(l[0]) }','go(l0, move F)','view String'),
 'struct set':('struct K<T, U> { g: move fn(view T) -> U }\nfn go<T, U>(l: [T], mut w: K<T, U>, move f: move fn(view T) -> U) -> U { w.g = move f; (w.g)(l[0]) }','{ var k: K<String, str> = K { g: move |b| "u" }; go(l0, mut k, move F) }','view String'),
 'alias':('fn go<T, U>(l: [T], move f: move fn(view T) -> U) -> U { let h = move f; h(l[0]) }','go(l0, move F)','view String'),
 'given on held':('struct K<T, U> { g: move fn(view T) -> U }\nfn gi<T, U>(l: [T], f: fn(view T) -> U) -> U { f(l[0]) }\nfn go<T, U>(l: [T], w: K<T, U>) -> U { gi(l, w.g) }','go(l0, K { g: move F })','view String'),
 'list of':('fn go<T, U>(l: [T], w: [move fn(view T) -> U]) -> U { w[0](l[0]) }','go(l0, [move F])','view String'),
 'option of':('fn go<T, U>(l: [T], w: Option<move fn(view T) -> U>) -> Option<U> { if w is Some(g) { Some(g(l[0])) } else { None } }','go(l0, Some(move F)) else { "" }','view String'),
 'tuple of':('fn go<T, U>(l: [T], w: (move fn(view T) -> U, u64)) -> U { (w.0)(l[0]) }','go(l0, (move F, 1))','view String'),
 'struct views':('fn go<T, U>(l: [T], w: K<T, U>) -> U { (w.g)(l[0]) }\nstruct K<T, U> { g: move fn(T) -> U }','go([l0[0][..]], K { g: move F })','str'),
 'fails':('enum Outcome<A, B> { Good(A), Bad(B) }\nfn go<T, U, E>(l: [T], f: fn(view T) -> Outcome<U, E>) -> Outcome<U, E> { f(l[0]) }','if go(l0, FE) is Bad(e) { e } else { "" }','view String'),
 'kept var':('fn go<T, U>(l: [T], f: fn(view T) -> U) -> U { var k = f(l[0]); for x in l { k = f(x) }; k }','go(l0, F)','view String'),
 'own list':('fn go<U>(l: [String], f: fn([String]) -> U) -> U needs Alloc { let k = ["q {l.len}".to_string()]; f(k) }','go(l0, F)','[String]'),
 'loop own':('fn go<U>(l: [String], f: fn(str) -> U, g: fn(U)) needs Alloc { for x in l { let t = "{x}".to_string(); g(f(t)) } }','{ var r = ""; go(l0, F, |u| { r = u }); r }','str'),
 'to closure':('fn gi<U>(f: fn(String) -> U) -> U needs Alloc { let t = "abc {1}".to_string(); f(t) }\nfn go<U>(l: [String], f: fn(str) -> U) -> U needs Alloc { gi(|x| f(x)) }','go(l0, F)','str'),
 'again':('fn go<T: Clone, U>(l: [T], n: u64, f: fn(view T) -> U) -> U needs Alloc { if n == 0 { let x = l[0].clone(); f(x) } else { go(l, n - 1, f) } }','go(l0, 2, F)','view String'),
 'again given':('fn go<T, U>(l: [T], n: u64, f: fn(view T) -> U) -> U { if n == 0 { f(l[0]) } else { go(l, n - 1, f) } }','go(l0, 2, F)','view String'),
 'moved list':('fn go<U>(move l: Vec<String>, f: fn(str) -> U) -> U { f(l[0]) }','go(move l0, F)','str'),
 'field':('fn go<T, U>(l: [T], move f: move fn(view T) -> U) -> U { let w = K { g: move f }; (w.g)(l[0]) }\nstruct K<T, U> { g: move fn(view T) -> U }','go(l0, move F)','view String'),
}
BODY={'view String':{'WRONG':['b[..]','b[1..]','if b.len > 2 { b[..] } else { y }','{ let k = b[..]; k }','{ let g = || b[..]; g() }','{ let g = |x: str| x; g(b) }','{ let o = kept; kept = b[..]; o }','{ kept = b[..]; kept }','{ if b.len > 2 { kept = b[..] }; if b.len > 3 { kept } else { y } }'],'right':['y','if b.len > 2 { y } else { "k" }','"lit"','{ let k = b[..]; if k.len > 2 { y } else { "k" } }','{ let o = kept; kept = y; o }','{ let g = |n: usize| if n > 2 { y } else { "k" }; g(b.len) }']},
'str':{'WRONG':['b','b[1..]'],'right':['y','if b.len > 2 { y } else { "k" }']},
'view str':{'WRONG':['*b','b[1..]'],'right':['y','if b.len > 2 { y } else { "k" }']},
'[String]':{'WRONG':['b[0][..]'],'right':['y','if b.len > 2 { y } else { "k" }']},
'[str]':{'WRONG':['b[0]'],'right':['y','if b.len > 2 { y } else { "k" }']}}
HOLD={
 'inline':('','|b: PT| BODY'),
 'let':('let c = |b: PT| BODY','c'),
 'let move':('let c = move |b: PT| BODY','c'),
 'let let':('let c = |b: PT| BODY; let d = c','d'),
 'var':('var c = |b: PT| BODY','c'),
 'tuple':('let c = (|b: PT| BODY, 1)','c.0'),
 'typed':('let c: move fn(PT) -> str = move |b| BODY','c'),
 'typed from':('let c: move fn(b: PT) -> str from b = move |b| BODY','c'),
 'typed ()':('let c: move fn(PT) -> str from () = move |b| BODY','c'),
 'param':('','P'),
 'moved in':('let g = move |b: PT| BODY; let c = move |b: PT| g(b)','c'),
 'wrapped':('let c = |b: PT| BODY','|b| c(b)'),
}
ONCE = {'opt'}


def progs():
    for (cn,(d,call,pt)),(hn,(let,given)) in itertools.product(CAL.items(),HOLD.items()):
        for tag,bodies in BODY[pt].items():
            tag = 'right' if cn=='concrete own' else tag
            for bi,body in enumerate(bodies):
                L=let; g=given; b2=body; pp=pt
                name=re.search(r'\b(F|G|GV|FO|FE)\b',call).group(1)
                if name!='F':
                    if 'typed' in hn or hn in('param',): 
                        continue
                    u={'G':'mut u: str, b: PT','GV':'mut u: Vec<str>, b: PT','FO':'b: PT','FE':'b: PT'}[name]
                    B={'G':'{ u = (BODY) }','GV':'{ u.push(BODY) }','FO':'Some(BODY)','FE':'if b.len > 900 { Good("n") } else { Bad(BODY) }'}[name]
                    L=L.replace('|b: PT| BODY',f'|{u}| {B}'); g=g.replace('|b: PT| BODY',f'|{u}| {B}')
                    if hn=='wrapped' and name not in('FO','FE'): g='|mut u, b| c(mut u, b)'
                if hn in('inline','wrapped') and re.search(r'move F',call): g='move '+g
                if re.search(r'\bkept\b',body): L='var kept = ""; '+L
                if re.search(r'\bkept\b',body) and hn=='param': continue
                if body.startswith('{ let o = kept; kept = b') and cn in ONCE: continue
                sub=lambda s: s.replace('PT',pt).replace('BODY',body)
                L,g=sub(L),sub(g)
                c2=re.sub(r'\b(F|G|GV|FO|FE)\b',lambda _:g,call)
                if hn in('inline','wrapped'): c2=c2.replace('move move','move')
                else: c2=c2.replace('move c.0','move c.0')
                if hn=='param':
                    if 'move F' in call: continue
                    inner=re.sub(r'\bF\b','p',call)
                    txt=H+d+f'\nfn via(l0: [String], p: fn({pt}) -> str) -> str needs Alloc {{ {inner} }}\nfn work(y: str) needs Alloc, Out {{\n    let r = {{ let l0 = [made(y, 1), made(y, 2)]; via(l0, |b| {body}) }}\n'
                else:
                    txt=H+d+f'\nfn work(y: str) needs Alloc, Out {{\n    let r = {{ let l0 = {'mk(y)' if 'move l0' in c2 else '[made(y, 1), made(y, 2)]'}; {L}\n {c2} }}\n'
                txt+='    let z = [made("zz", 7), made("zz", 8)]\n    Out.println("{r} {z.len}")\n}\nfn main() needs Alloc, Out { provide Alloc = Heap {}; work("why") }\n'
                yield tag,cn,hn,bi,txt


def ask(dream, f):
    r = subprocess.run([dream, 'check', str(f)], capture_output=True, text=True, timeout=60)
    return re.findall(r'error (E\d+): (.*)', r.stderr + r.stdout)


def judge(case):
    i, (tag, callee, holder, body, text) = case
    f = D / f'k{i}.dream'
    f.write_text(text)
    codes = ask(NEW, f)
    before = OLD and not ask(OLD, f)
    if codes and not any(c.startswith('E05') for c, _ in codes):
        return 'no program', i, callee, holder, codes[0]
    if tag == 'WRONG':
        return 'wrong refused' + ' now' * bool(before) if codes else 'WRONG ACCEPTED', i, callee, holder, codes[:1]
    return ('right refused' + ' now' * bool(before) if codes else 'right accepted' + ' now' * (before is False)), i, callee, holder, codes[:1]


def main():
    D.mkdir(exist_ok=True)
    jobs = int(os.environ.get('JOBS') or 5)
    only = sys.argv[1:]
    all_ = [(i, p) for i, p in enumerate(progs()) if all(o in p[:3] for o in only)]
    with cf.ThreadPoolExecutor(jobs) as pool:
        found = list(pool.map(judge, all_))
    print(dict(collections.Counter(x[0] for x in found)))
    for what in ('WRONG ACCEPTED', 'right refused now', 'no program'):
        l = [x for x in found if x[0] == what]
        for (callee, holder), n in collections.Counter((x[2], x[3]) for x in l).most_common(20 if what != 'no program' else 4):
            first = next(x for x in l if x[2:4] == (callee, holder))
            print(what, n, callee, '/', holder, D / f'k{first[1]}.dream', first[4])
    return any(x[0] == 'WRONG ACCEPTED' for x in found)


if __name__ == '__main__':
    sys.exit(main())
