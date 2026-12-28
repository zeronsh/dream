import pathlib,subprocess,os,sys,concurrent.futures as cf,collections,re
os.environ.setdefault('DREAM_VERIFY', '1')
H='''use std.alloc.Heap
struct S { a: usize, b: usize }
struct Pk { a: u8, b: u8, c: u16, d: bool }
struct V { v: Vec<usize>, w: Vec<usize>, n: usize }
struct N { s: S, t: S }
struct Op { o: usize?, b: usize }
enum En { One(usize, usize), Two { x: usize, y: Vec<usize> } }
@noinline
fn go(mut f: fn() -> usize) -> usize { let a = f(); a + f() * 1000 }
@noinline
fn one(mut f: fn()) { f() }
@noinline
fn both(mut x: usize, mut f: fn()) { x += 1; f(); x += 1; f() }
@noinline
fn both8(mut x: u8, mut f: fn()) { x += 1; f(); x += 1; f() }
@noinline
fn bothv(mut x: Vec<usize>, mut f: fn()) needs Alloc { for i in 0..20usize { x.push(i) }; f(); x.push(1); f() }
@noinline
fn after(mut f: fn(), mut x: usize) { x += 1; f(); x += 1; f() }
@noinline
fn two(mut f: fn(), mut g: fn()) { f(); g(); f(); g() }
@noinline
fn three(mut x: usize, mut y: usize, mut f: fn()) { x += 1; f(); y += 1; f() }
@noinline
fn grow(mut v: Vec<usize>) needs Alloc { for i in 0..9usize { v.push(i) } }
impl S {
  fn with(mut self, mut f: fn()) { self.a += 1; f(); self.a += 1 }
}
@noinline
fn once_only(f: once fn() -> usize) -> usize { f() }
service Note { fn add() }
struct Noted { all: mut usize }
impl Note for Noted { fn add(mut self) { self.all += 1 } }
@noinline
fn notes(mut x: usize) needs Note { Note.add(); x += 5; Note.add() }
@noinline
fn notes_f(mut f: fn()) needs Note { Note.add(); f(); Note.add() }
struct W { all: mut usize }
@noinline
fn holds(mut w: W, mut f: fn()) { w.all += 1; f(); w.all += 1 }
fn yields(mut x: usize, mut f: fn()) -> Iter<usize> { for i in 0..3usize { x += 1; f(); yield x } }
'''
s='var s = S { a: 1, b: 2 }\n '; e='\n Out.println("{s.a} {s.b}")'
p='var s = Pk { a: 1, b: 2, c: 3, d: false }\n '; pe='\n Out.println("{s.a} {s.b} {s.c} {s.d}")'
v='var s = V { v: [1usize], w: [2usize], n: 3 }\n '; ve='\n Out.println("{s.v.len} {s.w.len} {s.n}")'
t='var s = (1usize, 2usize)\n '; te='\n Out.println("{s.0} {s.1}")'
n='var s = N { s: S { a: 1, b: 2 }, t: S { a: 3, b: 4 } }\n '; ne='\n Out.println("{s.s.a} {s.s.b} {s.t.a} {s.t.b}")'
o='var s = Op { o: Some(1), b: 2 }\n '; oe='\n Out.println("{s.o else { 99 }} {s.b}")'
P={
'arg field, closure other field':(s+'both(mut s.a, mut || { s.b += 5 })'+e,'3 12'),
'after':(s+'after(mut || { s.b += 5 }, mut s.a)'+e,'3 12'),
'arg field, closure via inner':(s+'var f = || { s.b += 5 }\n both(mut s.a, mut || { f() })'+e,'3 12'),
'arg field, closure f':(s+'var f = || { s.b += 5 }\n both(mut s.a, mut f)'+e,'3 12'),
'arg field, both read':(s+'var f = || { s.b += 5 }\n both(mut s.a, mut || { f(); s.b += 1 })'+e,'3 14'),
'packed arg':(p+'both8(mut s.a, mut || { s.b += 5 })'+pe,'3 12 3 false'),
'packed two':(p+'two(mut || { s.a += 5 }, mut || { s.b += 5 })'+pe,'11 12 3 false'),
'packed inner':(p+'var f = || { s.a += 5 }\n one(mut || { f(); s.b += 1; s.c += 1; s.d = true; f() })'+pe,'11 3 4 true'),
'packed inner whole':(p+'var f = || { s = Pk { a: s.a + 1, b: 9, c: 8, d: true } }\n one(mut || { f(); s.b += 1; f(); s.c += 1 })'+pe,'3 9 9 true'),
'two closures':(s+'two(mut || { s.a += 5 }, mut || { s.b += 5 })'+e,'11 12'),
'two closures inner':(s+'var f = || { s.a += 5 }\n two(mut f, mut || { s.b += 5 })'+e,'11 12'),
'two closures inner2':(s+'var f = || { s.a += 5 }\n var g = || { s.b += 5 }\n two(mut f, mut g)'+e,'11 12'),
'both inner in one':(s+'var f = || { s.a += 5 }\n var g = || { s.b += 5 }\n one(mut || { f(); g(); f(); g() })'+e,'11 12'),
'three':(n+'three(mut s.s.a, mut s.t.a, mut || { s.t.b += 5 })'+ne,'2 2 4 14'),
'vec field':(v+'bothv(mut s.v, mut || { grow(mut s.w) })'+ve,'22 19 3'),
'vec field, inner':(v+'var f = || grow(mut s.w)\n bothv(mut s.v, mut || { f(); s.n += 1 })'+ve,'22 19 5'),
'self and closure':(n+'s.s.with(mut || { s.t.a += 5 })'+ne,'3 2 8 4'),
'tuple field':(t+'both(mut s.0, mut || { s.1 += 5 })'+te,'3 12'),
'holder':(s+'{ var w = (mut s.a, 1usize); one(mut || { w.0 += 1; s.b += 5 }) }'+e,'2 7'),
'some binding':(o+'if s.o is Some(mut q) { one(mut || { q += 1; s.b += 5 }) }'+oe,'2 7'),
'some binding inner':(o+'if s.o is Some(mut q) { var f = || { q += 1 }\n one(mut || { f(); s.b += 5; f() }) }'+oe,'3 7'),
'some binding two':(o+'if s.o is Some(mut q) { two(mut || { q += 1 }, mut || { s.b += 5 }) }'+oe,'3 12'),
'some binding arg':(o+'if s.o is Some(mut q) { both(mut q, mut || { s.b += 5 }) }'+oe,'3 12'),
'some binding arg2':(o+'if s.o is Some(mut q) { both(mut s.b, mut || { q += 1 }) }'+oe,'3 4'),
'destructure':(s+'match mut s { S { a: mut a, b: mut b } => one(mut || { a += 1; b += 5 }) }'+e,'2 7'),
'destructure s':(s+'match s { S { a: mut a, .. } => one(mut || { a += 1; s.b += 5 }) }'+e,'2 7'),
'destructure inner':(s+'match s { S { a: mut a, b: mut b } => { var f = || { a += 1 }\n one(mut || { f(); b += 5; f() }) } }'+e,'3 7'),
'destructure inner s':(s+'match s { S { a: mut a, .. } => { var f = || { a += 1 }\n one(mut || { f(); s.b += 5; f() }) } }'+e,'3 7'),
'destructure inner s first':(s+'match s { S { a: mut a, .. } => { var f = || { s.b += 5 }\n one(mut || { f(); a += 1; f() }) } }'+e,'2 12'),
'destructure whole then read':(s+'match s { S { a: mut a, .. } => { a += 1\n one(mut || { s.b += 5; s.a += 1 }) } }'+e,'3 7'),
'packed match':(p+'match s { Pk { a: mut a, .. } => { var f = || { a += 1 }\n one(mut || { f(); s.b += 5; f() }) } }'+pe,'3 7 3 false'),
'packed match two':(p+'match s { Pk { a: mut a, b: mut b, .. } => { var f = || { a += 1 }\n one(mut || { f(); b += 5; f(); s.c += 1 }) } }'+pe,'3 7 4 false'),
'packed match arg':(p+'match s { Pk { a: mut a, .. } => both8(mut a, mut || { s.b += 5 }) }'+pe,'3 12 3 false'),
'tuple match':(t+'match s { (mut a, _) => { var f = || { a += 1 }\n one(mut || { f(); s.1 += 5; f() }) } }'+te,'3 7'),
'enum':('var s = En.One(1, 2)\n match s { One(mut a, mut b) => { var f = || { a += 1 }\n one(mut || { f(); b += 5; f() }) }, _ => {} }\n if s is One(a, b) { Out.println("{a} {b}") }','3 7'),
'nested part of part':(n+'match s { N { s: mut q, .. } => { var f = || { q.a += 1 }\n one(mut || { f(); q.b += 5; s.t.a += 1; f() }) } }'+ne,'3 7 4 4'),
'nested part of part arg':(n+'match s { N { s: mut q, .. } => both(mut q.a, mut || { q.b += 5; s.t.a += 1 }) }'+ne,'3 12 5 4'),
'nested and its field':(n+'match s { N { s: mut q, .. } => { match q { S { a: mut a, .. } => { var f = || { a += 1 }\n one(mut || { f(); q.b += 5; s.t.a += 1; f() }) } } } }'+ne,'3 7 4 4'),
'iter':(s+'for x in yields(mut s.a, mut || { s.b += 5 }) { let _ = x }'+e,'4 17'),
'iter inner':(s+'var f = || { s.b += 5 }\n for x in yields(mut s.a, mut || { f(); s.b += 1 }) { let _ = x }'+e,'4 20'),
'iter match':(s+'match s { S { a: mut a, .. } => { for x in yields(mut a, mut || { s.b += 5 }) { let _ = x } } }'+e,'4 17'),
'iter body':(s+'for x in yields(mut s.a, mut || {}) { s.b += x }'+e,'4 11'),
'same type fields':(n+'var f = || { s.s.a += 1 }\n one(mut || { f(); s.t = S { a: s.t.b, b: s.t.a }; f(); s.s.b += 5 })'+ne,'3 7 4 3'),
'single field struct':('var s = (S { a: 1, b: 2 },)\n var f = || { s.0.a += 1 }\n one(mut || { f(); s = (S { a: s.0.a + 10, b: s.0.b + 5 },); f() })\n Out.println("{s.0.a} {s.0.b}")','13 7'),
'single field match':('var s = (1usize, ())\n match s { (mut a, _) => { var f = || { a += 1 }\n one(mut || { f(); a += 10; f() }) } }\n Out.println("{s.0}")','13'),
'part changed, whole read after':(s+'var r = 0usize\n match s { S { a: mut a, .. } => { var f = || { a += 1 }\n r = once_only(|| { f(); s.a * 10 + s.b }) } }\n Out.println("{r} {s.a}")','22 2'),
'part changed, part read after':(n+'var r = 0usize\n match s { N { s: mut q, .. } => { var f = || { q.a += 1 }\n r = once_only(|| { f(); s.s.a * 10 + s.s.b }) } }\n Out.println("{r} {s.s.a}")','22 2'),
'whole changed after part':(s+'var r = 0usize\n match s { S { a: mut a, .. } => { var f = || { a += 1 }\n r = once_only(|| { f(); s.a += 1; s.a * 10 + s.b }) } }\n Out.println("{r} {s.a}")','32 3'),
'some changed, whole read after':(o+'var r = 0usize\n if s.o is Some(mut q) { var f = || { q += 1 }\n r = once_only(|| { f(); (s.o else { 0 }) * 10 + s.b }) }\n Out.println("{r}")','22'),
'handler, other field':(s+'{ provide Note = Noted { all: mut s.a }; notes(mut s.b) }'+e,'3 7'),
'handler, closure':(s+'{ provide Note = Noted { all: mut s.a }; notes_f(mut || { s.b += 5 }) }'+e,'3 7'),
'holder, closure':(s+'holds(mut W { all: mut s.a }, mut || { s.b += 5 })'+e,'3 7'),
'holder kept, closure':(s+'{ var w = W { all: mut s.a }\n holds(mut w, mut || { s.b += 5 }) }'+e,'3 7'),
'single wrap, field arg':('var s = (S { a: 1, b: 2 },)\n both(mut s.0.a, mut || { s.0.b += 5 })\n Out.println("{s.0.a} {s.0.b}")','3 12'),
}
ROOT=pathlib.Path(__file__).resolve().parents[2]
B=os.environ.get('DREAM',str(ROOT/'target/debug/dream'))
D=os.environ.get('DREAM_FUZZ_KEEP',str(ROOT/'target/whole_and_part')); os.makedirs(D,exist_ok=True)
MODES=([],['-O'],['--small'],['--interp'])
def one(kv):
    (n,wrap),(b,w)=kv; f=f"{D}/{re.sub(r'[^a-z0-9]+','_',n)}_{wrap}.dream"
    if wrap=='param':
        d,rest=b.split('\n ',1); show=rest.rsplit('\n ',1); m=re.match(r'var s = (.*)',d)
        ty={'S':'S','P':'Pk','V':'V','N':'N','O':'Op','E':'En'}.get(d[8]) or {'var s = (1usize, 2usize)':'(usize, usize)','var s = (S { a: 1, b: 2 },)':'(S,)','var s = (1usize, ())':'(usize, ())'}[d]
        src=H+f'@noinline\nfn work(mut s: {ty}) needs Alloc, Out {{\n {show[0]}\n {show[1]} }}\nfn main() needs Out {{\n provide Alloc = Heap {{}}\n {d}\n work(mut s)\n}}\n'
    else: src=H+'fn main() needs Out {\n provide Alloc = Heap {}\n '+b+'\n}\n'
    open(f,'w').write(src)
    c=subprocess.run([B,'check','--no-cache',f],capture_output=True,text=True)
    if c.returncode: return n,wrap,'refused',(re.findall(r'error (E\d+: [^\n]{0,120})',c.stdout+c.stderr) or [c.stderr[:200]])[0]
    r=[subprocess.run([B,'run',*m,'--no-cache',f],capture_output=True,text=True,timeout=60) for m in MODES]; r=[x.stdout.strip() or x.stderr[-100:] for x in r]
    return n,wrap,'right' if all(x==w for x in r) else 'WRONG',(w,r)
with cf.ThreadPoolExecutor(8) as ex: R=list(ex.map(one,[((n,w),x) for n,x in P.items() for w in('local','param')]))
print(collections.Counter(x[2] for x in R))
for x in R:
    if x[2]!='right' or '-v' in sys.argv: print(*x)
sys.exit(any(x[2]=='WRONG' for x in R))
