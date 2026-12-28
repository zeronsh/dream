import random,sys,subprocess,os,pathlib,tempfile
from concurrent.futures import ThreadPoolExecutor
os.environ.setdefault('DREAM_VERIFY', '1')
D=os.environ.get('DREAM') or str(pathlib.Path(__file__).resolve().parents[2]/'target/fastrel/dream'); W=os.environ.get('DREAM_FUZZ_KEEP') or tempfile.mkdtemp(prefix='dream-records-'); os.makedirs(W,exist_ok=True)
INTS=['i8','i16','i32','i64','u8','u16','u32','u64']
PRE='''use std.vec.vec_repeat

fn draw(mut s: u64) -> u64 {
    s = s ^ (s << 13)
    s = s ^ (s >> 7)
    s = s ^ (s << 17)
    s >> 20
}
'''
def cond(r,t,flags,d=2):
    if d and r.random()<0.5: return f'({cond(r,t,flags,d-1)} {r.choice(["&&","||","!=","=="])} {cond(r,t,flags,d-1)})'
    if flags and r.random()<0.6: return r.choice(['','!'])+r.choice(flags)
    c='1.0' if t[0]=='f' else r.choice(['3','7','50'])
    return f'({r.choice(["x","x","y"])} {r.choice(["<",">","==","<=","!="])} {r.choice([c,"c","y" if r.random()<0.3 else c])})'
def flags(r,k):
    t=r.choice(INTS+['f32','f64']); fl=t[0]=='f'; names=['p','q'][:r.choice([1,1,2])]
    state=[f'    var {n} = {r.choice(["true","false"])}' for n in names]+['    var times = 0usize','    var sum: '+t+' = 0'+('.0' if fl else '')]
    gathers=r.random()<0.5; seen=[] if gathers and r.random()<0.7 else names
    body=[f'times += {cond(r,t,seen)} as usize']
    if not fl and r.random()<0.5: body.append(f'if {cond(r,t,seen)} {{ sum = sum +% y }}')
    if r.random()<0.4: body.append(f'd[i] = if {cond(r,t,seen)} {{ x }} else {{ {r.choice(["y","c"])} }}')
    if r.random()<0.15: body.append(f'if {cond(r,t,seen,1)} {{ break }}')
    def next(n):
        if not gathers: return cond(r,t,[m for m in names if m!=n] if r.random()<0.8 else names)
        parts=[n]+[cond(r,t,[],1) for _ in range(r.choice([1,1,2,3]))]; r.shuffle(parts); o=r.choice(['|','&'])
        return f' {o} '.join(f'({x})' for x in parts) if r.random()<0.8 else f'({parts[0]} | {parts[1]})'+''.join(f' & ({x})' for x in parts[2:])
    body+=[f'let {n}2 = {next(n)}' for n in names]+[f'{n} = {n}2' for n in names]
    loop='\n'.join('        '+x for x in body)
    return t,f'''@noinline
fn f{k}(a: [{t}], b: [{t}], mut d: [{t}], c: {t}) -> String
    requires a.len == b.len && b.len == d.len && a.len > 5
    needs Alloc
{{
{chr(10).join(state)}
    for i in 0..a.len {{
        let (x, y) = (a[i], b[i])
{loop}
    }}
    "{{times}} {{sum:?}} {' '.join('{'+n+'}' for n in names)}"
}}
'''
def fn(r,k):
    if r.random()<0.35: return flags(r,k)
    t=r.choice(INTS+['i32','f32','f64','f32','f64']); fl=t[0]=='f'; cc=r.choice(['<','<=','>','>=','<','>']); n=f'f{k}'
    least=cc[0]=='<'; worst=('1.0e30' if least else '-1.0e30') if fl else f'{t}.MAX' if least else f'{t}.MIN'
    if r.random()<0.4: worst=r.choice(['1.0','5.0','-3.0']) if fl else r.choice(['1','7','0'])
    key=r.choice(['a[i]','a[i]','a[i]',f'(a[i] {"+" if fl else "+%"} b[i])',f'(a[i] {"-" if fl else "^"} c)'])
    by=r.choice([1,1,1,1,2,3]); start=r.choice([0,0,1,5]); state=[f'    var best: {t} = {worst}']; then=[f'best = x']; out=['best']
    shape=r.randrange(8); extra='';sums=[]
    if shape==0:
        state=['    var at = 0usize']; then=['at = i']; out=['at']
        test=f'{key} {cc} {key.replace("[i]","[at]")}'; head=''
    else:
        head=f'            let x = {key}\n'; test=f'x {cc} best' if r.random()<0.7 else f'best {">" if least else "<"}{cc[1:]} x'
        if shape in (1,2,3): state.append('    var at = n'); then.append('at = i'+r.choice(['',' * 3',' + 1'])); out.append('at')
        if shape in (3,4): state.append(f'    var other: {t} = b[0]'); then.append('other = b[i]'); out.append('other')
        if shape==5: head+=''; then=[f'best = x'] ; extra+=f'            d[i] = best\n'
        if shape==6: state.append('    var times = 0usize'); then.append('times += 1'); out.append('times')
        if shape==7 and not fl: then=None
    if r.random()<0.3 and not fl: state.append(f'    var sum: {t} = 0'); extra+='            sum = sum +% b[i]\n'; out.append('sum')
    if r.random()<0.2: extra+=r.choice(['            d[i] = b[i]\n',f'            d[i] = {key}\n'])
    update=f'            if {test} {{ {"; ".join(then)} }}\n' if then else f'            best = {"min" if least else "max"}(best, x)\n'
    if r.random()<0.2: update,extra=extra+update,''
    loop=f'''        var i = {start}usize
        while i < n {{
{head}{update}{extra}            i += {by}
        }}''' if r.random()<0.7 else f'''        var i = n
        while i > {start} {{
            i -= 1
{head}{update}{extra}        }}'''
    show=' '.join('{'+o+(':?' if fl and o in('best','other') else '')+'}' for o in out)
    return t,f'''@noinline
fn {n}(a: [{t}], b: [{t}], mut d: [{t}], c: {t}) -> String
    requires a.len == b.len && b.len == d.len && a.len > 5
    needs Alloc
{{
    let n = a.len
{chr(10).join(state)}
    {{
{loop}
    }}
    "{show}"
}}
'''
def data(r,t,name,shape):
    fl=t[0]=='f'; m=r.choice([3,100,1000])
    e={'random':f'(draw(mut s) % {m}) as i64','rising':'i as i64','falling':'(n - i) as i64','noisy':f'(i * {r.choice([1,5])}) as i64 + (draw(mut s) % {m}) as i64','same':'3i64','rare':f'if draw(mut s) % 400 == 0 {{ (draw(mut s) % 5000) as i64 }} else {{ {r.choice([0,50])}i64 }}'}[shape]
    v=f'({e}) as {t}' if not fl else f'if draw(mut s) % {r.choice([7,300])} == 0 {{ 0.0 / zero as {t} }} else {{ ({e}) as {t} }}' if r.random()<0.3 else f'({e}) as {t}'
    if fl and r.random()<0.2: v=f'0.0 - ({v})'
    return f'        for i in 0..n {{ {name}[i] = {v} }}\n'
def one(seed):
    r=random.Random(seed); body=PRE; main=''
    for k in range(10):
        t,f=fn(r,k); body+=f; z='0.0' if t[0]=='f' else '0'
        for _ in range(4):
            n=r.choice([6,7,130,255,256,257,258,383,384,385,389,511,600,1100,2000]); s=r.randrange(1,2**62)
            main+=f'    {{\n        let n = {n}usize\n        var s = {s}u64\n        let zero = (s >> 63) as i64\n        var (a, b, d) = (vec_repeat({z} as {t}, n), vec_repeat({z} as {t}, n), vec_repeat({z} as {t}, n))\n'
            main+=data(r,t,'a',r.choice(['random','rising','falling','noisy','same','rare']))+data(r,t,'b',r.choice(['random','noisy']))
            main+=f'        let shown = f{k}(a[..], b[..], mut d[..], {r.randrange(1,9)}{".0" if t[0]=="f" else ""})\n        var h = 7u64\n        for x in d[..] {{ h = (h ^ {"x.to_bits() as u64" if t[0]=="f" else "x as i64 as u64" if t!="u64" else "x"}) *% 31 }}\n        Out.println("{k} {n} {{shown}} {{h}}")\n    }}\n'
    p=f'{W}/{seed}'; open(p+'.dream','w').write(body+'fn main()\n    needs Out, Alloc\n{\n'+main+'}\n'); outs=[]
    for m in ('--debug','--release'):
        b=subprocess.run([D,'build',m,'-j','1','--no-cache','-o',p+m,p+'.dream'],capture_output=True,text=True)
        if b.returncode: return seed,m,'BUILD '+b.stderr[:700]
        try: q=subprocess.run([p+m],capture_output=True,text=True,timeout=20)
        except subprocess.TimeoutExpired: return seed,m,'TIMEOUT'
        outs.append((q.returncode,q.stdout,q.stderr[:80]))
        os.remove(p+m)
    if outs[0]!=outs[1]: return seed,[x for x in zip(outs[0][1].split('\n'),outs[1][1].split('\n')) if x[0]!=x[1]][:3],outs[0][0],outs[1][0]
    if outs[0][0]: return seed,'STOPPED',outs[0]
    os.remove(p+'.dream')
if len(sys.argv)!=3: sys.exit('usage: records.py FIRST_SEED COUNT')
a,n=int(sys.argv[1]),int(sys.argv[2])
with ThreadPoolExecutor(8) as ex: res=[x for x in ex.map(one,range(a,a+n)) if x]
print(len(res),'bad of',n)
for x in res[:6]: print(*x)
if res: print('programs kept in',W)
sys.exit(bool(res))
