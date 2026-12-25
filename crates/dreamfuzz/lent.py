import random,re,subprocess,sys,os,concurrent.futures,pathlib
D=os.environ.get('DREAM') or str(pathlib.Path(__file__).resolve().parents[2]/'target/fastrel/dream')
HEAD='''struct Ui { items: Vec<u32> }
fn quiet(mut a: Ui, inside: fn(mut Ui)) { inside(mut a) }
fn el(mut a: Ui, inside: fn(mut Ui)) needs Alloc { inside(mut a); a.items.push(1) }
fn both(mut a: Ui, mut b: Ui, inside: fn(mut Ui, mut Ui)) { inside(mut a, mut b) }
fn made(make: fn() -> Ui, inside: fn(mut Ui)) { var a = make(); inside(mut a) }
fn keeps(move a: Ui, inside: fn(mut Ui)) -> Ui { var a = move a; inside(mut a); a }
trait Pages { fn view(mut self, mut ui: Ui) needs Alloc; fn lend(mut self, inside: fn(mut Ui)) }
struct Keep { last: Ui }
impl Pages for Keep {
fn view(mut self, mut ui: Ui) needs Alloc { swap(mut self.last, mut ui); ui.items.push(2) }
fn lend(mut self, inside: fn(mut Ui)) { inside(mut self.last) }
}
fn shell<G: Pages>(mut a: Ui, mut g: G) needs Alloc { el(mut a) |mut a| { g.view(mut a) } }
fn lends<G: Pages>(mut a: Ui, mut g: G) needs Alloc { g.lend(|mut b| swap(mut a, mut b)); a.items.push(3) }
fn deep(mut a: Ui, inside: fn(mut Ui)) needs Alloc { el(mut a) |mut b| { quiet(mut b) |mut c| { inside(mut c) } } }
'''.split('\n')[:-1]
class S:
    def __init__(s,k,a=(),body=()): s.k,s.a,s.body=k,a,list(body)
class Gen:
    def __init__(s,r): s.r=r; s.n=0
    def name(s,p): s.n+=1; return f'{p}{s.n}'
    def block(s,uis,lists,keeps,depth,size):
        r=s.r; uis,lists,keeps=list(uis),list(lists),list(keeps); out=[]
        for _ in range(size):
            k=r.random()
            if k<.12 or len(uis)<2:
                n=s.name('u'); out.append(S('new',(n,r.random()<.7))); uis.append(n)
            elif k<.17: n=s.name('l'); out.append(S('list',(n,))); lists.append(n)
            elif k<.22: n=s.name('k'); out.append(S('keep',(n,))); keeps.append(n)
            elif k<.36: a,b=r.sample(uis,2); out.append(S('swap',(a,b)))
            elif k<.44: a,b=r.sample(uis,2); out.append(S('replace',(a,b)))
            elif k<.50: out.append(S('push',(r.choice(uis),)))
            elif k<.55 and lists: out.append(S('put',(r.choice(lists),r.choice(uis))))
            elif k<.58 and lists: out.append(S('out',(r.choice(lists),r.choice(uis))))
            elif k<.63: out.append(S('read',(r.choice(uis),)))
            elif k<.66 and lists: out.append(S('readlist',(r.choice(lists),)))
            elif k<.70 and keeps: out.append(S(r.choice(['shell','lends','swapkeep']),(r.choice(uis),r.choice(keeps))))
            elif k<.73: out.append(S('return'))
            elif depth:
                z=r.randint(1,5); q=s.name('q')
                if k<.80: out.append(S('arena',(r.choice(['Arena(4096)','Heap {}']),),s.block(uis,lists,keeps,depth-1,z+2)))
                elif k<.84:
                    a,b=r.sample(uis,2); p=s.name('q'); rest=[u for u in uis if u not in(a,b)]
                    out.append(S('both',(a,b,q,p),s.block(rest+[q,p],lists,keeps,depth-1,z)))
                elif k<.87: out.append(S('made',(q,),s.block(uis+[q],lists,keeps,depth-1,z)))
                elif k<.90:
                    n=s.name('u'); a=r.choice(uis); rest=[u for u in uis if u!=a]
                    out.append(S('keeps',(n,a,q),s.block(rest+[q],lists,keeps,depth-1,z))); uis.append(n)
                elif k<.92 and keeps:
                    g=r.choice(keeps); out.append(S('lend',(g,q),s.block(uis+[q],lists,[x for x in keeps if x!=g],depth-1,z)))
                elif k<.94: out.append(S('if',(),s.block(uis,lists,keeps,depth-1,z)))
                else:
                    a=r.choice(uis); rest=[u for u in uis if u!=a]
                    out.append(S(r.choice(['quiet','quiet','el','deep']),(a,q),s.block(rest+[q],lists,keeps,depth-1,z)))
        return out
def start(r):
    g=Gen(r); first=[]
    for i in range(3): first.append(S('new',(g.name('u'),r.random()<.8)))
    first.append(S('keep',(g.name('k'),))); first.append(S('list',(g.name('l'),)))
    us=[s.a[0] for s in first if s.k=='new']
    inner=g.block(us,[first[4].a[0]],[first[3].a[0]],4,4)
    ar=S('arena',(r.choice(['Arena(4096)','Heap {}']),),g.block(us,[first[4].a[0]],[first[3].a[0]],3,5))
    tail=g.block(us,[first[4].a[0]],[first[3].a[0]],1,4)
    return first+[ar]+inner+tail+[S('read',(u,)) for u in us]
def show(body,out,at):
    for s in body:
        a=s.a; k=s.k; at[len(out)]=(body,s)
        close=None
        if k=='new': out.append(f'var {a[0]} = Ui {{ items: [{"7" if a[1] else ""}] }}')
        elif k=='list': out.append(f'var {a[0]}: Vec<Ui> = []')
        elif k=='keep': out.append(f'var {a[0]} = Keep {{ last: Ui {{ items: [8] }} }}')
        elif k=='swap': out.append(f'swap(mut {a[0]}, mut {a[1]})')
        elif k=='replace': out.append(f'{a[0]} = replace(mut {a[1]}, Ui {{ items: [5] }})')
        elif k=='push': out.append(f'{a[0]}.items.push(4)')
        elif k=='put': out.append(f'{a[0]}.push(replace(mut {a[1]}, Ui {{ items: [] }}))')
        elif k=='out': out.append(f'if {a[0]}.pop() is Some(x) {{ {a[1]} = move x }}')
        elif k=='read': out.append(f'if {a[0]}.items.len > 100 {{ panic("a") }}')
        elif k=='readlist': out.append(f'for x in {a[0]} {{ if x.items.len > 100 {{ panic("a") }} }}')
        elif k=='swapkeep': out.append(f'swap(mut {a[0]}, mut {a[1]}.last)')
        elif k in('shell','lends'): out.append(f'{k}(mut {a[0]}, mut {a[1]})')
        elif k=='return': out.append('if maybe { return }')
        elif k=='if': out.append('if maybe {'); close='}'
        elif k=='arena': out+=['{']; at[len(out)]=(body,s); out.append(f'provide Alloc = {a[0]}'); close='}'
        elif k=='both': out.append(f'both(mut {a[0]}, mut {a[1]}) |mut {a[2]}, mut {a[3]}| {{'); close='}'
        elif k=='made': out.append(f'made(|| Ui {{ items: [6] }}) |mut {a[0]}| {{'); close='}'
        elif k=='keeps': out.append(f'var {a[0]} = keeps(replace(mut {a[1]}, Ui {{ items: [9] }}), |mut {a[2]}| {{'); close='})'
        elif k=='lend': out.append(f'{a[0]}.lend(|mut {a[1]}| {{'); close='})'
        elif k in('quiet','el','deep'): out.append(f'{k}(mut {a[0]}) |mut {a[1]}| {{'); close='}'
        if close:
            show(s.body,out,at); at[len(out)]=(body,s); out.append(close)
TAKEN=[0]; INSIDE=[0]
def inside(b,run):
    for x in b:
        if run and x.k in('swap','replace','put','swapkeep','shell','lends'): INSIDE[0]+=1
        inside(x.body,run or x.k in('quiet','el','deep','both','made','keeps','lend'))
class Hole(Exception): pass
class Ret(Exception): pass
class V:
    def __init__(s,home=None): s.home=home
class C:
    def __init__(s,v): s.v=v
class Run:
    def __init__(s,r): s.r=r; s.dead=set(); s.n=0
    def need(s,v,why):
        if v.home in s.dead: raise Hole(why+': dead')
    def grow(s,v,cur,why):
        s.need(v,why)
        if v.home is None: v.home=cur
        elif v.home!=cur: raise Hole(why+': foreign')
    def take(s,c,nv): v=c.v; c.v=nv; return v
    def drop(s,v,cur): pass
    def go(s,body,env,cur):
        env=dict(env)
        for t in body:
            a,k=t.a,t.k
            if k=='new': env[a[0]]=C(V(cur if a[1] else None))
            elif k=='list': env[a[0]]=[]
            elif k=='keep': env[a[0]]=C(V(cur))
            elif k in('swap','swapkeep'): x,y=env[a[0]],env[a[1]]; x.v,y.v=y.v,x.v
            elif k=='replace': env[a[0]].v=s.take(env[a[1]],V(cur))
            elif k=='push': s.grow(env[a[0]].v,cur,'push')
            elif k=='put': env[a[0]].append(s.take(env[a[1]],V()))
            elif k=='out':
                if env[a[0]]: env[a[1]].v=env[a[0]].pop()
            elif k=='read': s.need(env[a[0]].v,'read')
            elif k=='readlist':
                for x in env[a[0]]: s.need(x,'readlist')
            elif k=='shell':
                x,y=env[a[0]],env[a[1]]; x.v,y.v=y.v,x.v; s.grow(x.v,cur,'shell'); s.grow(x.v,cur,'shell')
            elif k=='lends': x,y=env[a[0]],env[a[1]]; x.v,y.v=y.v,x.v; s.grow(x.v,cur,'lends')
            elif k=='return':
                if s.r.random()<.5: raise Ret()
            elif k=='if':
                if s.r.random()<.5: s.go(t.body,env,cur)
            elif k=='arena':
                s.n+=1; me=s.n
                try: s.go(t.body,env,me)
                finally: s.dead.add(me)
            else:
                e=dict(env); after=None
                if k=='both': e[a[2]],e[a[3]]=env[a[0]],env[a[1]]
                elif k=='made': e[a[0]]=C(V(cur))
                elif k=='keeps': c=C(s.take(env[a[1]],V(cur))); e[a[2]]=c; env[a[0]]=c
                elif k=='lend': e[a[1]]=env[a[0]]
                else: e[a[1]]=env[a[0]]
                try: s.go(t.body,e,cur)
                except Ret: pass
                if k in('el','deep'): s.grow(env[a[0]].v,cur,k)
def one(first,count):
    folder=pathlib.Path(os.environ.get('DREAM_FUZZ_KEEP') or 'made'); folder.mkdir(exist_ok=True); path=folder/f'{first}.dream'
    fns=[]
    for seed in range(first,first+count):
        r=random.Random(seed); fns.append((seed,start(r)))
    for turn in range(60):
        out=list(HEAD); at={}
        for seed,b in fns:
            out.append(f'fn f{seed}(maybe: bool) needs Alloc {{'); show(b,out,at); out.append('}')
        out.append('fn main() {}'); path.write_text('\n'.join(out))
        p=subprocess.run([D,'check','--no-cache',str(path)],capture_output=True,text=True)
        text=p.stdout+p.stderr
        if 'error' not in text: break
        lines=set(int(x) for x in re.findall(r'\.dream:(\d+):\d+: error',text))
        for m in re.findall(r'also at ([\d:, ]+)',text): lines|=set(int(x) for x in re.findall(r'(\d+):\d+',m))
        gone=0
        for l in sorted(lines):
            if l-1 in at:
                body,s=at[l-1]
                if any(x is s for x in body): body[:]=[x for x in body if x is not s]; gone+=1; TAKEN[0]+=1
        if not gone: return [('stuck',first,text[:600])],0,0
    else: return [('long',first,'')],0,0
    bad=[]; kept=0; cl=0
    def count(b):
        return sum(1+count(x.body) for x in b)
    for seed,b in fns:
        kept+=count(b); inside(b,False)
        for i in range(30):
            try: Run(random.Random(i)).go(b,{},0)
            except Ret: pass
            except Hole as h: bad.append(('hole',seed,str(h),str(path))); break
    return bad,kept,len(fns)
if __name__=='__main__':
    first,n,jobs=map(int,sys.argv[1:4]); step=25; bad=[];kept=fn=0
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        for b,k,f in ex.map(lambda i:one(i,step),range(first,first+n,step)): bad+=b;kept+=k;fn+=f
    print(f'{fn} functions, {kept} statements kept, {TAKEN[0]} taken out, {INSIDE[0]} kept that move memory inside of callbacks, {len(bad)} bad')
    for b in bad[:12]: print(*b)
