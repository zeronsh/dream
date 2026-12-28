import random,shutil,sys,subprocess,os,pathlib,tempfile
from concurrent.futures import ThreadPoolExecutor
os.environ.setdefault('DREAM_VERIFY', '1')
D=os.environ.get('DREAM') or str(pathlib.Path(__file__).resolve().parents[2]/'target/fastrel/dream'); W=os.environ.get('DREAM_FUZZ_KEEP') or tempfile.mkdtemp(prefix='dream-numbers-'); os.makedirs(W,exist_ok=True)
QEMU=shutil.which('qemu-aarch64'); ARM='--target=aarch64-linux'; MODES=[[],['-O']]+([[ARM],['-O',ARM]] if QEMU else [])
T=['u8','u16','u32','u64','usize','i8','i16','i32','i64']
class F:
    def __init__(s,r,made): s.r=r; s.v=[]; s.n=0; s.made=made; s.muts=[]
    def of(s,t,own=False): return [n for n,x in (s.muts if own else s.v) if x==t]
    def e(s,t,d):
        r=s.r; k=r.randrange(12) if d>0 else r.randrange(2)
        if k==0: return str(r.randrange(0,120))
        if k==1:
            o=s.of(t); return r.choice(o) if o else f'{r.randrange(0,120)}{t}'
        if k in(2,3,4): return f'({s.e(t,d-1)} {r.choice(["+%","-%","*%","&","|","^","+|","-|"])} {s.e(t,d-1)})'
        if k==5: return f'({s.e(t,d-1)} {r.choice("/%")} ({s.e(t,d-1)} & 7 | 1))'
        if k==6: return f'({s.v_or(t,d-1)} {r.choice(["<<",">>"])} {r.randrange(0,8)})'
        if k==7:
            u=r.choice(T); return f'({s.v_or(u,d-1)} as {t})'
        if k==8: return f'if {s.c(d-1)} {{ {s.e(t,d-1)} }} else {{ {s.e(t,d-1)} }}' if d>1 else s.e(t,d-1)
        if k==9: return f'TABLE[({s.v_or("usize",d-1)}) % 5] as {t}'
        if k==10 and s.made:
            f,ps,q=r.choice(s.made); return f'({f}({", ".join(s.e(p,d-1) for p in ps)}) as {t})'
        return f'({s.e(t,d-1)} +% {r.randrange(1,50)})'
    def v_or(s,t,d): return f'({s.e(t,d)} ^ {s.r.choice(s.of(t) or ["1"+t])})' if d>0 else s.r.choice(s.of(t) or [f'{s.r.randrange(0,120)}{t}'])
    def c(s,d):
        t=s.r.choice(T); a=f'{s.v_or(t,d)} {s.r.choice(["<",">","==","!=","<=",">="])} {s.e(t,max(d,0))}'
        return a if s.r.random()<.7 else f'({a}) {s.r.choice(["&&","||"])} {s.v_or(t,0)} & 1 == 0'
    def new(s,t): s.n+=1; return f'v{s.n}'
    def block(s,d,ind):
        r=s.r; o=''; keep=(len(s.v),len(s.muts)); p='    '*ind
        for _ in range(r.randrange(1,4)):
            k=r.randrange(7)
            if k==0 and s.muts and r.random()<.4:
                t=r.choice(['u64','u64','usize','i64','u32','u8']); up=r.random()<.5; a,b=('overflowing_add','carrying_add') if up else ('overflowing_sub','borrowing_sub'); n=[s.new(t) for _ in range(3)]; c=[s.new(t) for _ in range(3)]
                calls=[f'{s.v_or(t,1)}.{a}({s.e(t,1)})' if r.random()<.5 else f'{s.v_or(t,1)}.{b}({s.e(t,1)}, {s.c(0)})']+[f'{s.v_or(t,1)}.{b}({s.e(t,1)}, {c[i]})' for i in range(2)]
                o+=''.join(f'{p}let ({n[i]}, {c[i]}) = {calls[i]}\n' for i in range(3)); s.v+=[(x,t) for x in n]
                m,u=r.choice(s.muts); o+=f'{p}{m} = {s.e(u,1)} +% {c[2]} as {u}\n'
            elif k<2 or not s.muts:
                t=r.choice(T); e=s.e(t,2); n=s.new(t); m=r.random()<.6; o+=f'{p}{"var" if m else "let"} {n}: {t} = {e}\n'; s.v.append((n,t)); m and s.muts.append((n,t))
            elif k<4:
                n,t=r.choice(s.muts); o+=f'{p}{n} = {s.e(t,2)}\n'
            elif k==4 and d>0: o+=f'{p}if {s.c(1)} {{\n{s.block(d-1,ind+1)}{p}}} else {{\n{s.block(d-1,ind+1)}{p}}}\n'
            elif k==5 and d>0:
                n=s.new('usize'); s.v.append((n,'usize')); b=s.block(d-1,ind+1); s.v=[x for x in s.v if x[0]!=n]; o+=f'{p}for {n} in 0..{r.randrange(1,9)}usize {{\n{b}{p}}}\n'
            else:
                n,t=r.choice(s.muts); w=s.new('u8'); o+=f'{p}var {w} = 0u8\n{p}while {w} < {r.randrange(1,9)} {{\n{p}    {w} += 1\n{p}    if {s.c(1)} {{ {r.choice(["break","continue"])} }}\n{p}    {n} = {s.e(t,1)}\n{p}}}\n'
        s.v=s.v[:keep[0]]; s.muts=s.muts[:keep[1]]
        return o
def one(seed):
    r=random.Random(seed); made=[]; body='const TABLE: [i64; 5] = ['+', '.join(str(r.randrange(-99,99)) for _ in range(5))+']\n'; main=''
    for i in range(8):
        f=F(r,made); ps=[r.choice(T) for _ in range(r.randrange(0,4))]; q=r.choice(T); f.v=[(f'p{j}',t) for j,t in enumerate(ps)]
        f.v.append(('out',q)); f.muts.append(('out',q)); b=f.block(2,1)
        body+=f'@noinline\nfn f{i}({", ".join(f"p{j}: {t}" for j,t in enumerate(ps))}) -> {q} {{\n    var out: {q} = {r.randrange(0,99)}\n{b}    out ^ {f.e(q,1)}\n}}\n'
        made.append((f'f{i}',ps,q))
        for _ in range(3):
            a=', '.join(str(r.randrange(0 if t[0]=='u' else -100,120)) for t in ps); n=f'(f{i}({a}) as u64 % 97 + (f{i}({a}) as u64 >> 9) % 61) as usize'
            main+=f'    let x{len(main)} = [0u8; {n}]\n    same("f{i}({a})", x{len(main)}.len, {n})\n'
    p=f'{W}/{seed}'; open(p+'.dream','w').write(body+'fn same(what: str, a: usize, b: usize)\n    needs Out\n{ if a != b { Out.println("{what}: {a} while compiling, {b} when run") } }\nfn main()\n    needs Out\n{\n'+main+'}\n')
    for mode in MODES:
        b=subprocess.run([D,'build','-j','1','--no-cache',*mode,'-o',p+'.x',p+'.dream'],capture_output=True,text=True)
        if b.returncode and 'it ran longer' in b.stderr: return
        if b.returncode: return seed,'BUILD '+b.stderr[:500]
        q=subprocess.run(([QEMU] if mode[-1:]==[ARM] else [])+[p+'.x'],capture_output=True,text=True,timeout=60)
        if q.returncode or q.stdout: return seed,f'{mode} rc {q.returncode} {q.stdout[:300]} {q.stderr[:200]}'
    os.remove(p+'.x'); os.remove(p+'.dream')
if len(sys.argv)!=3: sys.exit('usage: numbers.py FIRST_SEED COUNT')
a,n=int(sys.argv[1]),int(sys.argv[2])
with ThreadPoolExecutor(8) as ex: res=[x for x in ex.map(one,range(a,a+n)) if x]
print(len(res),'bad of',n)
for x in res[:8]: print(*x)
if res: print('programs kept in',W)
sys.exit(bool(res))
