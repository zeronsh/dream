import os, pathlib, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/release/dream'))
D = tempfile.mkdtemp(prefix='generic_cells')
H='''use std.refs.Ref
struct S<T> { c: Ref<T> }
struct Q<T> { l: Vec<Ref<T>> }
fn cell<T>(s: S<T>) -> Ref<T> { s.c }
fn cellf<T>(s: S<T>) -> Ref<T> from s { s.c }
fn pass<T>(c: Ref<T>) -> Ref<T> from c { c }
fn other<T>(a: Ref<T>, b: Ref<T>, k: bool) -> Ref<T> from (a, b) { if k { a } else { b } }
impl<T: Copy> S<T> { fn me(self) -> Ref<T> from self { self.c } }
impl<T: Copy> Q<T> { fn at(self, i: usize) -> Ref<T> from self { self.l[i] } }
'''
F={
'field':'s.c.set(v)','cell':'cell(s).set(v)','cellf':'cellf(s).set(v)','let':'let c = cellf(s)\n c.set(v)','me':'s.me().set(v)','pass':'pass(s.c).set(v)','passpass':'pass(cellf(s)).set(v)',
'other':'other(s.c, cell(s), true).set(v)','if':'let c = if true { cell(s) } else { s.c }\n c.set(v)','copy':'let w = v\n cell(s).set(w)','loop':'for i in 0..2 { cell(s).set(v) }','closure':'let f = || cell(s).set(v)\n f()','swap':'let old = cell(s).get()\n cell(s).set(v)\n s.c.set(old)\n cell(s).set(v)'}
QF={'at':'q.at(0).set(v)','index':'q.l[0].set(v)','at pass':'pass(q.at(0)).set(v)','at let':'let c = q.at(0)\n c.set(v)'}
VAL={'str':('str','"a"','t[..]','let t: String = "loc{7u32}"','{x}'),'list':('[u32]','base[..]','t[..]','let t: Vec<u32> = [7u32, 8]','{x.len}'),'ref':('Ref<u32>','Ref.new(1u32)','Ref.new(8u32)','provide Alloc = Heap {}','{x.get()}')}
P={}
for q,FF in ((0,F),(1,QF)):
  for n,b in FF.items():
    for vn,(ty,init,short,own,show) in VAL.items():
      sig='q: Q<T>' if q else 's: S<T>'; mk='Q { l: [Ref.new(%s)] }'%init if q else 'S { c: Ref.new(%s) }'%init; get='o.l[0]' if q else 'o.c'
      fn='fn p<T: Copy>(%s, v: T) { %s }\n'%(sig,b)
      for w,body in {'W inner':'let o = %s\n { %s\n p(o, %s) }\n let x = %s.get()\n Out.println("%s")'%(mk,own,short,get,show),
                 'R outer':'%s\n let o = %s\n p(o, %s)\n let x = %s.get()\n Out.println("%s")'%(own if vn!='ref' else '',mk,short,get,show),
                 'W ret':None}.items():
        if body is None:
            if vn=='ref': continue
            body='let o = %s\n fill(o)\n let x = %s.get()\n Out.println("%s")'%(mk,get,show)
            g=fn+'fn fill(%s) needs Alloc { %s\n p(%s, %s) }\n'%(sig.replace('T>',ty+'>') if vn!='list' else sig.replace('T>',ty+'>'),own,sig[0],short)
        else: g=fn
        P[(w,n,vn)]=H+g+'fn main() needs Out { provide Alloc = Heap {}\n let base: Vec<u32> = [1u32, 2]\n %s\n}\n'%body
      if vn!='ref':
        for w,cl in (('R from',' from t'),('W nofrom','')):
          P[(w,n,vn)]=H+fn+'fn go(%s%s, t: %s) { p(%s, t) }\nfn main() needs Out { provide Alloc = Heap {}\n let base: Vec<u32> = [1u32, 2]\n let o = %s\n go(o, %s)\n let x = %s.get()\n Out.println("%s")\n}\n'%(sig.replace('T>',ty+'>'),cl,ty,sig[0],mk,init,get,show)
        P[('R local',n,vn)]=H+fn+'fn go(t: %s) needs Alloc, Out { let base: Vec<u32> = [1u32, 2]\n let o = %s\n p(o, t)\n let x = %s.get()\n Out.println("%s") }\nfn main() needs Out { provide Alloc = Heap {}\n let base: Vec<u32> = [1u32, 2]\n go(%s)\n}\n'%(ty,mk.replace('base[..]','t'),get,show,init)
        P.pop(('R outer',n,vn),None)
for n,b in {'v in w':'cell(w).set(v)','mk':'let c = Ref.new(v)\n c.set(w.c.get())\n w.c.set(v)'}.items():
    P[('R self','pair '+n,'str')]=H+'fn p<T: Copy>(v: T, w: S<T>) needs Alloc { %s }\nfn main() needs Out { provide Alloc = Heap {}\n let o = S { c: Ref.new("a") }\n p("b", o)\n Out.println(o.c.get()) }\n'%b
def one(k):
    q = '%s/%s.dream' % (D, '_'.join(k).replace(' ', '_'))
    open(q, 'w').write(P[k])
    x = subprocess.run([NEW, 'run', '--interp', '--no-cache', q], capture_output=True, text=True, errors='replace', stdin=subprocess.DEVNULL, timeout=60)
    t = x.stdout + x.stderr
    e = [l.split('dream:')[-1] for l in t.splitlines() if 'error E' in l]
    return k, 'refused' if e else 'exit %d' % x.returncode, (e or [t[-160:]])[0][:170]


bad, n = {}, {'wrong accepted': 0, 'wrong refused': 0, 'right accepted': 0, 'right refused': 0}
with ThreadPoolExecutor(6) as ex:
    for k, h, m in ex.map(one, P):
        key = ('wrong ' if k[0][0] == 'W' else 'right ') + ('refused' if h == 'refused' else 'accepted')
        n[key] += 1
        if key in ('wrong accepted', 'right refused') or h not in ('refused', 'exit 0'):
            bad.setdefault((key, h, k[0], m.split(': ', 1)[-1][:90]), []).append(k[1] + '/' + k[2])
print(n)
for k, v in bad.items():
    print(*k, len(v), v[:6])
sys.exit(n['wrong accepted'] > 0 or any(k[1] not in ('refused', 'exit 0') for k in bad))
