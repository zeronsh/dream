import collections, concurrent.futures as cf, os, pathlib, re, shutil, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
H='''use std.alloc.{Arena, Heap}
use std.refs.Ref
struct V { a: [u8; 4], s: [u8] }
struct M<T> { x: T }
struct Q<T> { c: Ref<T> }
fn v7() -> V { V { a: [7; 4], s: [] } }
fn v1() -> V { V { a: [1; 4], s: [] } }
fn clobber(n: u32) -> u32 { let a = [n; 64]; var s = 0; for x in a { s = s +% x }; s }
trait Un {}
impl Un for V {}
'''
SELF='V { a: self.a, s: self.a[..] }'
W={
'self':('trait Tr { fn m(self) -> Self from self }','impl Tr for V { fn m(self) -> V { %s } }'%SELF,'T: Tr','b.m()'),
'option':('trait Tr { fn m(self) -> Option<Self> from self }','impl Tr for V { fn m(self) -> Option<V> { Some(%s) } }'%SELF,'T: Tr','(b.m() else { loop {} })'),
'pair':('trait Tr { fn m(self) -> (Self, u8) from self }','impl Tr for V { fn m(self) -> (V, u8) { (%s, 1) } }'%SELF,'T: Tr','b.m().0'),
'super':('trait Up { fn m(self) -> Self from self }\ntrait Tr: Up {}','impl Up for V { fn m(self) -> V { %s } }\nimpl Tr for V {}'%SELF,'T: Tr','b.m()'),
'two bounds':('trait Tr { fn m(self) -> Self from self }','impl Tr for V { fn m(self) -> V { %s } }'%SELF,'T: Un + Tr','b.m()'),
'two traits':('trait Lk { fn l(self) -> [u8] from self }\ntrait Tr { fn w(self, s: [u8]) -> Self from (self, s) }','impl Lk for V { fn l(self) -> [u8] { self.a[..] } }\nimpl Tr for V { fn w(self, s: [u8]) -> V { V { a: self.a, s } } }','T: Lk + Tr','b.w(b.l())'),
'two traits unsaid':('trait Lk { fn l(self) -> [u8] }\ntrait Tr { fn w(s: [u8]) -> Self }','impl Lk for V { fn l(self) -> [u8] { self.a[..] } }\nimpl Tr for V { fn w(s: [u8]) -> V { V { a: [7; 4], s } } }','T: Lk + Tr','T.w(b.l())'),
'other':('trait Tr { fn w(self, o: Self) -> Self from o }','impl Tr for V { fn w(self, o: V) -> V { V { a: o.a, s: o.a[..] } } }','T: Tr','b.w(b)'),
'view':('trait Tr { fn w(o: view Self) -> Self from o }','impl Tr for V { fn w(o: view V) -> V { V { a: o.a, s: o.a[..] } } }','T: Tr','T.w(b)'),
'slice':('trait Tr { fn w(o: [Self]) -> Self from o }','impl Tr for V { fn w(o: [V]) -> V { V { a: o[0].a, s: o[0].a[..] } } }','T: Tr','SLICE'),
'filled':('trait Tr { fn w(self, mut o: Self from self) }','impl Tr for V { fn w(self, mut o: V from self) { o.s = self.a[..] } }','T: Tr + Copy','FILL'),
'gives':('trait Tr<U> { fn g(self) -> U from self }','impl Tr<V> for V { fn g(self) -> V { %s } }'%SELF,'T, G: Tr<T>','b.g()'),
'callback':('','','T','CB'),
'callback view':('','','T','CBV'),
'fails':('trait Tr { fn m(self) -> u8 fails M<Self> from self }','impl Tr for V { fn m(self) -> u8 fails M<V> from self { fail M { x: %s } } }'%SELF,'T: Tr','(match try b.m() { Ok(_) => loop {}, Err(e) => e.x })'),
}
IN={'one':('B','v','b'),'box':('M<B>','M { x: v7() }','b.x'),'array':('[B; 1]','[v7()]','b[0]'),'slice':('[B]','[v7()]','b[0]'),'view':('view B','v','b'),'list':('Vec<B>','[v7()]','b[0]'),'maybe':('Option<B>','Some(v7())','(b else { loop {} })')}
def prog(w,i,out,said,where,right):
    trait,impl,bound,e=W[w]
    ty,val,get=IN[i]
    g='G' if w=='gives' else 'T'
    ty=ty.replace('B',g)
    cb=''; more=''
    pre=''
    if e=='CB': cb=', f: fn(q: T) -> T from q'; more=', |q| V { a: q.a, s: q.a[..] }'; e='f(b)'
    if e=='CBV': cb=', f: fn(q: view T) -> T from q'; more=', |q| V { a: q.a, s: q.a[..] }'; e='f(b)'
    if e=='SLICE':
        if i not in('array','slice','list'): return None
        e='T.w(b)' if i!='array' else 'T.w(b[..])'
    elif e=='FILL':
        pre='var o = %s; %s.w(mut o); '%(get,get); e='o'
    else:
        e=re.sub(r'\bb\b',get,e)
    fr=' from b' if said else ''
    al=' needs Alloc'
    if out=='result': gen=f'fn k<{bound}>(b: {ty}{cb}) -> T{fr}{al} {{ {pre}{e} }}'; mk='{ %s\n k(%s'+more+') }'; use=('fn u() -> V{al} {{ {own}k({val}{more}) }}','let x = u()')
    elif out=='maybe result': gen=f'fn k<{bound}>(b: {ty}{cb}) -> Option<T>{fr}{al} {{ {pre}Some({e}) }}'; use=('fn u() -> Option<V>{al} {{ {own}k({val}{more}) }}','let x = u() else { return }')
    elif out=='list result': gen=f'fn k<{bound}>(b: {ty}{cb}) -> Vec<T>{fr}{al} {{ {pre}[{e}] }}'; use=('fn u() -> Vec<V>{al} {{ {own}k({val}{more}) }}','let l = u()\n let x = l[0]')
    elif out=='push': gen=f'fn k<{bound}>(mut l: Vec<T>{fr}, b: {ty}{cb}){al} {{ {pre}l.push({e}) }}'; use=('fn u(mut l: Vec<V>){al} {{ {own}k(mut l, {val}{more}) }}','var l: Vec<V> = []\n u(mut l)\n let x = l[0]')
    elif out=='field': gen=f'fn k<{bound}>(mut l: M<T>{fr}, b: {ty}{cb}){al} {{ {pre}l.x = {e} }}'; use=('fn u(mut l: M<V>){al} {{ {own}k(mut l, {val}{more}) }}','var l = M { x: v1() }\n u(mut l)\n let x = l.x')
    elif out=='mut': gen=f'fn k<{bound}>(mut l: T{fr}, b: {ty}{cb}){al} {{ {pre}l = {e} }}'; use=('fn u(mut l: V){al} {{ {own}k(mut l, {val}{more}) }}','var l = v1()\n u(mut l)\n let x = l')
    else:
        C={'cell':('Ref<T>','c.set(E)','Ref<V>','Ref.new(v1())','c.get()'),
           'cell of a box':('Ref<M<T>>','c.set(M { x: E })','Ref<M<V>>','Ref.new(M { x: v1() })','c.get().x'),
           'cells':('Vec<Ref<T>>','c[0].set(E)','Vec<Ref<V>>','[Ref.new(v1())]','c[0].get()'),
           'cell in a struct':('Q<T>','c.c.set(E)','Q<V>','Q { c: Ref.new(v1()) }','c.c.get()'),
           'cell of a list':('Ref<[T]>',None,None,None,None)}[out]
        if C[1] is None: return None
        bound=bound.replace('T','T: Copy + ',1).replace('+ : ','+ ').replace('+ , ',', ') if 'Copy' not in bound else bound
        bound=bound.rstrip('+ ')
        gen=f'fn k<{bound}>(c: {C[0]}{fr}, b: {ty}{cb}){al} {{ {pre}{C[1].replace("E",e)} }}'
        use=(f'fn u(c: {C[2]}){{al}} {{{{ {{own}}k(c, {{val}}{{more}}) }}}}',f'let c = {C[3]}\n u(c)\n let x = {C[4]}')
    own={'local':'let v = v7(); ','temp':''}[where]
    if val=='v': val='v' if where=='local' else 'v7()'
    elif where=='local': own='let v = %s; '%val; val='v'
    if right:
        own=''; val='v'
        VT=IN[i][0].replace('B','V')
        u=use[0].replace('fn u(','fn u(v: %s, '%VT,1).replace('(v: %s, )'%VT,'(v: %s)'%VT)
        if out in('result','maybe result','list result'): u=u.replace('{al}',' from v{al}')
        else:
            a,b=u.split(', ',1); h=b.index(')'); u=a+', '+b[:h]+' from v'+b[h:]
        fn=u.format(al=al,own='',val='v',more=more.replace('{','{').replace('}','}'))
        arg=IN[i][1].replace('v7()','v7()')
        body='let v = %s\n '%(arg if arg!='v' else 'v7()')+use[1].replace('u(','u(v, ').replace('u(v, )','u(v)')
        body='work(v7(), %s)\n}\nfn work(z: V, v: %s) needs Alloc, Out {\n '%(arg if arg!='v' else 'v7()',VT)+use[1].replace('u(','u(v, ').replace('u(v, )','u(v)')
    else:
        fn=use[0].format(al=al,own=own,val=val,more=more); body=use[1]
    return H+trait+'\n'+impl+'\n'+gen+'\n'+fn+'\nfn main() needs Out { provide Alloc = Heap {}\n '+body+'\n let q = clobber(77)\n Out.println("{x.s[0]} {x.s.len} {q}") }\n'
OUT=['result','maybe result','list result','push','field','mut','cell','cell of a box','cells','cell in a struct']
def all_():
    P={}
    for w in W:
        for i in IN:
            for o in OUT:
                for said in (0,1):
                    for where in ('local','temp'):
                        p=prog(w,i,o,said,where,False)
                        if p: P[('wrong',w,i,o,'said' if said else 'unsaid',where)]=p
                    p=prog(w,i,o,said,'local',True)
                    if p: P[('right',w,i,o,'said' if said else 'unsaid','param')]=p
    return P
def run(tool,p):
    x=subprocess.run([tool,'run','--interp','--no-cache',p],capture_output=True,text=True,errors='replace',stdin=subprocess.DEVNULL,timeout=60)
    t=x.stdout+x.stderr
    codes=sorted({l.split('error ')[1][:5] for l in t.splitlines() if ': error E' in l})
    if codes: return 'refused '+' '.join(codes),t
    return ('ran' if x.returncode==0 else 'undefined' if 'undefined' in t else 'exit %d'%x.returncode),t
def main():
    if len(sys.argv) > 1 and sys.argv[1] == 'show':
        return print(all_()[tuple(sys.argv[2].split('/'))])
    kinds = sys.argv[1:] or list(W)
    programs = {k: s for k, s in all_().items() if k[1] in kinds}
    folder = pathlib.Path(tempfile.mkdtemp(prefix='dream-shows-itself-'))

    def one(k):
        path = folder / ('_'.join(k).replace(' ', '-') + '.dream')
        path.write_text(programs[k])
        return k, run(NEW, str(path))
    seen, bad = collections.Counter(), []
    with cf.ThreadPoolExecutor(int(os.environ.get('JOBS') or 5)) as pool:
        for k, (said, _) in pool.map(one, programs):
            seen[k[0], said.split()[0]] += 1
            if k[0] == 'wrong' and not said.startswith('refused') or said.startswith(('undefined', 'exit')):
                bad.append(('/'.join(k), said))
    shutil.rmtree(folder)
    print(dict(seen))
    for x in bad[:20]:
        print(*x)
    print(len(bad), 'to look at')
    sys.exit(bool(bad))


if __name__ == '__main__':
    main()
