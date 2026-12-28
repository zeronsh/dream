import random, struct, subprocess, sys, os, pathlib, tempfile
from concurrent.futures import ThreadPoolExecutor
os.environ.setdefault('DREAM_VERIFY', '1')
D=os.environ.get('DREAM') or str(pathlib.Path(__file__).resolve().parents[2]/'target/fastrel/dream'); W=os.environ.get('DREAM_FUZZ_KEEP') or tempfile.mkdtemp(prefix='dream-pack-'); os.makedirs(W,exist_ok=True)
class G:
    def __init__(s, seed):
        s.r=random.Random(seed); s.decls=[]; s.kinds={}; s.n=0
    PR=['u8','u16','u32','u64','i8','i16','i32','i64','usize','isize','f32','f64','bool','char','()','String','Duration','Time']
    KEY=['u8','u16','i32','u64','String','char','bool','()']
    def ty(s, d, params=()):
        r=s.r
        if params and r.random()<.35: return r.choice(params)
        x=r.random()
        if d<=0 or x<.35: return r.choice(s.PR)
        if x<.45: return ('Option', s.ty(d-1,params))
        if x<.52: return ('Result', s.ty(d-1,params), s.ty(d-1,params))
        if x<.68: return ('Vec', s.ty(d-1,params))
        if x<.74: return ('Map', r.choice(s.KEY), s.ty(d-1,params))
        if x<.78: return ('Set', r.choice(s.KEY))
        if x<.86: return ('Tup', s.ty(d-1,params), s.ty(d-1,params))
        c=[k for k in s.kinds if k!='']
        if not c: return r.choice(s.PR)
        k=r.choice(c); np=len(s.kinds[k][1])
        return ('User',k)+tuple(s.ty(d-1,params) for _ in range(np))
    def decl(s):
        r=s.r; name='T%d'%s.n; s.n+=1
        np=r.choice([0,0,0,1,2]); params=['P%d'%i for i in range(np)]
        me=('User',name)+tuple(params)
        def fty():
            if r.random()<.08: return ('Vec',me)
            if r.random()<.04: return ('Map',r.choice(s.KEY),me)
            return s.ty(2,params)
        if r.random()<.55:
            fs=[('f%d'%i,fty()) for i in range(r.choice([0,1,2,3,4,6,9]))]
            for p in params:
                fs.append(('g'+p,p))
            s.kinds[name]=('struct',params,fs)
        else:
            nv=r.choice([1,2,3,5,8,8,300 if r.random()<.2 else 4]); vs=[]
            for i in range(nv):
                sh=r.random()
                if nv>10 and i<nv-3: sh=0
                n=r.choice([1,2,3])
                if sh<.35: vs.append(('V%d'%i,None,[]))
                elif sh<.7: vs.append(('V%d'%i,'t',[(str(j),fty()) for j in range(n)]))
                else: vs.append(('V%d'%i,'s',[('f%d'%j,fty()) for j in range(n)]))
            for p in params: vs.append(('W'+p,'t',[('0',p)]))
            s.kinds[name]=('enum',params,vs)
        g='<'+','.join(params)+'>' if params else ''
        k,_,b=s.kinds[name]
        if k=='struct': body=', '.join('%s: %s'%(a,show(t)) for a,t in b)
        else: body=', '.join(v+('' if not sh else '('+', '.join(show(t) for _,t in f)+')' if sh=='t' else ' { '+', '.join('%s: %s'%(a,show(t)) for a,t in f)+' }') for v,sh,f in b)
        s.decls.append('@derive(Pack, Debug)\n%s %s%s { %s }'%(k,name,g,body))
    def text(s):
        r=s.r; n=r.choice([0,1,2,5,9]) if r.random()<.95 else r.choice([254,255,256,300])
        return ''.join(r.choice('abz ßé€𝄞x0') for _ in range(n))
    def val(s, t, d):
        r=s.r
        if t in ('u8','u16','u32','u64','i8','i16','i32','i64','usize','isize','Duration'):
            b={'usize':64,'isize':64,'Duration':64}.get(t) or int(t[1:]); sg=t[0]in'iD'
            v=r.choice([0,1,2**(b-1)-1,2**b-1 if not sg else -1,r.getrandbits(b-1), -(2**(b-1)) if sg else 2**(b-1)])
            by=(v%2**b).to_bytes(b//8,'little')
            e=str(v)
            if t!='Duration' and sg and v==-(2**(b-1)): e='%s.MIN'%t
            elif t=='Duration' and v==-(2**63): e='i64.MIN'
            elif t=='Duration': pass
            else: e='(%s%s)'%(v,t) if v>=0 else '(%d%s)'%(v,t)
            return ('Duration { nanos: %s }'%e if t=='Duration' else e), by
        if t=='Time':
            a=r.randrange(-10**12,10**12); n=r.choice([0,999999999,r.randrange(10**9)])
            return 'Time { seconds: %d, nanos: %d }'%(a,n), struct.pack('<qI',a,n)
        if t=='f32' or t=='f64':
            b=int(t[1:]); v=r.choice([0,1<<(b-1),r.getrandbits(b)])
            return '%s.from_bits(%d)'%(t,v), v.to_bytes(b//8,'little')
        if t=='bool': v=r.random()<.5; return ('true' if v else 'false'), bytes([v])
        if t=='char': c=r.choice('a0ß€𝄞\ud7ff\ue000\U0010ffff'); return "\\u{%x}"%ord(c) and "'\\u{%x}'"%ord(c), struct.pack('<I',ord(c))
        if t=='()': return '()', b''
        if t=='String':
            x=s.text(); b=x.encode(); return '"%s".to_string()'%x, cnt(len(b))+b
        k=t[0]
        if k=='Option':
            if r.random()<.35 or d<=0: return 'none<%s>()'%show(t[1]), b'\0'
            e,b=s.val(t[1],d-1); return 'some<%s>(%s)'%(show(t[1]),e), b'\1'+b
        if k=='Result':
            i=r.randrange(2); e,b=s.val(t[1+i],d-1)
            return '%s<%s, %s>(%s)'%(['okay','erred'][i],show(t[1]),show(t[2]),e), bytes([i])+b
        if k=='Tup':
            a,b=s.val(t[1],d-1); c,e=s.val(t[2],d-1); return 'pair<%s, %s>(%s, %s)'%(show(t[1]),show(t[2]),a,c), b+e
        if k in('Vec','Map','Set'):
            n=0 if d<=0 else r.choice([0,1,2,3,7] if d>2 else [0,1,2]); 
            if k=='Vec':
                xs=[s.val(t[1],d-1) for _ in range(n)]
                if n and r.random()<.02: xs=(xs*300)[:r.choice([254,255,256])]
                e='vec0<%s>()'%show(t[1])
                if len(xs)>12 or sum(len(x[0]) for x in xs)>3000: 
                    if len(xs)>12:
                        x=xs[0]; xs=[x]*len(xs)
                        return 'fill<%s>(%d, || %s)'%(show(t[1]),len(xs),x[0]), cnt(len(xs))+x[1]*len(xs)
                if xs: e='vec%d<%s>(%s)'%(len(xs),show(t[1]),', '.join(x[0] for x in xs))
                return e, cnt(len(xs))+b''.join(x[1] for x in xs)
            seen=[];es=[]
            for _ in range(n):
                kk=s.val(t[1],d-1)
                if kk[1] in seen: continue
                seen.append(kk[1]); v=s.val(t[2],d-1) if k=='Map' else ('()',b'')
                es.append((kk,v))
            n=len(es)
            if k=='Map': e='map%d<%s, %s>(%s)'%(n,show(t[1]),show(t[2]),', '.join('%s, %s'%(a[0],b[0]) for a,b in es))
            else: e='set%d<%s>(%s)'%(n,show(t[1]),', '.join(a[0] for a,b in es))
            return e, cnt(n)+b''.join(a[1]+b[1] for a,b in es)
        name=t[1]; kd,ps,b=s.kinds[name]; env=dict(zip(ps,t[2:]))
        if kd=='struct':
            xs=[(f,s.val(sub(ft,env),d-1)) for f,ft in b]
            lit=', '.join('%s: %s'%(f,x[0]) for f,x in xs)
            ex='%s { %s }'%(name,lit) if b else '%s {}'%name
            return s.typed(t,ex), b''.join(x[1] for _,x in xs)
        cand=list(range(len(b)))
        i=r.choice(cand)
        if len(b)>10 and r.random()<.6: i=r.choice([len(b)-1,len(b)-2,255,256])
        v,sh,fs=b[i]
        xs=[(f,s.val(sub(ft,env),d-1)) for f,ft in fs]
        ex='%s.%s'%(name,v)
        if sh=='t': ex+='('+', '.join(x[0] for _,x in xs)+')'
        elif sh=='s': ex+=' { '+', '.join('%s: %s'%(f,x[0]) for f,x in xs)+' }'
        tag=bytes([i]) if len(b)<=256 else struct.pack('<H',i)
        return s.typed(t,ex), tag+b''.join(x[1] for _,x in xs)
    def typed(s,t,ex):
        if len(t)==2: return ex
        return 'same<%s>(%s)'%(show(t),ex)
def cnt(n): return bytes([n]) if n<255 else b'\xff'+struct.pack('<Q',n)
def sub(t,env):
    if isinstance(t,str): return env.get(t,t)
    if t[0]=='User': return ('User',t[1])+tuple(sub(x,env) for x in t[2:])
    return (t[0],)+tuple(sub(x,env) for x in t[1:])
def show(t):
    if isinstance(t,str): return t
    if t[0]=='Tup': return '(%s, %s)'%(show(t[1]),show(t[2]))
    if t[0]=='User': return t[1]+('<%s>'%', '.join(map(show,t[2:])) if len(t)>2 else '')
    return '%s<%s>'%(t[0],', '.join(map(show,t[1:])))
HELP='''use std.pack.{Pack, PackError, from_bytes, shape_of, to_bytes}
use std.time.{Duration, Time}
fn same<T>(move x: T) -> T { x }
fn none<T>() -> Option<T> { None }
fn some<T>(move x: T) -> Option<T> { Some(move x) }
fn okay<T, E>(move x: T) -> Result<T, E> { Ok(move x) }
fn erred<T, E>(move x: E) -> Result<T, E> { Err(move x) }
fn pair<A, B>(move a: A, move b: B) -> (A, B) { (move a, move b) }
fn fill<T>(n: usize, make: fn() -> T) -> Vec<T> needs Alloc { var v: Vec<T> = []; for _ in 0..n { v.push(make()) }; v }
'''
for n in range(13):
    HELP+='fn vec%d<T>(%s) -> Vec<T> needs Alloc { var v: Vec<T> = []; %s; v }\n'%(n,', '.join('move a%d: T'%i for i in range(n)),'; '.join('v.push(move a%d)'%i for i in range(n)) or 'let _ = 0')
for n in range(8):
    HELP+='fn map%d<K: Hash + Eq, V>(%s) -> Map<K, V> needs Alloc { var v: Map<K, V> = Map.new(); %s; v }\n'%(n,', '.join('move k%d: K, move v%d: V'%(i,i) for i in range(n)),'; '.join('v.insert(move k%d, move v%d)'%(i,i) for i in range(n)) or 'let _ = 0')
    HELP+='fn set%d<K: Hash + Eq>(%s) -> Set<K> needs Alloc { var v: Set<K> = Set.new(); %s; v }\n'%(n,', '.join('move k%d: K'%i for i in range(n)),'; '.join('v.insert(move k%d)'%i for i in range(n)) or 'let _ = 0')
HELP=HELP.replace('; let _ = 0;',';').replace(' let _ = 0;','').replace('let _ = 0; ','')
HELP+='''
fn check<T: Pack + Debug>(name: str, value: T, want: str, seed: u64) needs Alloc, Out {
    let bytes = to_bytes(value)
    var hex: String = ""
    for b in bytes { hex.push_str("{b:02x}") }
    if hex != want { Out.println("BAD {name}: bytes {hex} want {want}") }
    match try from_bytes<T>(bytes) {
        Ok(again) => {
            if to_bytes(again) != bytes { Out.println("BAD {name}: packs again to other bytes") }
            let (a, b): (String, String) = ("{again:?}", "{value:?}")
            if a != b { Out.println("BAD {name}: {a} is not {b}") }
        }
        Err(e) => Out.println("BAD {name}: {e:?} {hex}")
    }
    let step = bytes.len / LIMIT + 1
    for n in (0..bytes.len).step_by(step) {
        if !(try from_bytes<T>(bytes[..n]) is Err(TooShort { .. })) { Out.println("BAD {name}: prefix {n} of {hex}") }
    }
    var longer = bytes.clone()
    longer.push(0)
    if !(try from_bytes<T>(longer) is Err(NotRead { left: 1 })) { Out.println("BAD {name}: longer") }
    var state = seed
    for round in 0..ROUNDS {
        var hurt = bytes.clone()
        state = state *% 6364136223846793005 +% 1442695040888963407
        if round % 4 == 3 {
            hurt.clear()
            var s = state
            for _ in 0..state >> 58 {
                s = s *% 6364136223846793005 +% 1442695040888963407
                hurt.push(if s >> 60 < 4 { 255 } else if s >> 60 < 12 { (s >> 40) as u8 & 3 } else { (s >> 40) as u8 })
            }
        } else if hurt.len > 0 {
            let at = (state >> 33) as usize % hurt.len
            hurt[at] = if round % 4 == 0 { (state >> 20) as u8 } else if round % 4 == 1 { 255 } else { hurt[at] +% 1 }
        }
        if try from_bytes<T>(hurt) is Ok(other) {
            let once = to_bytes(other)
            if once != hurt { Out.println("BAD {name}: {hurt:?} packs again to {once:?}") }
        }
    }
}
'''
def program(seed, small=False):
    g=G(seed); r=g.r
    for _ in range(3 if small else 7): g.decl()
    out=[]
    main=[]; k=0; tries=0; n=2 if small else 14
    while k<n and tries<60:
        tries+=1
        t=g.ty(3)
        if isinstance(t,str): 
            if r.random()<.8: continue
        e,b=g.val(t,2 if small else r.choice([1,2,3,4]))
        if len(e)>(1500 if small else 12000) or len(b)>40000: continue
        out.append('fn c%d() needs Alloc, Out {\n    let value: %s = %s\n    check("c%d", value, "%s", %d)\n}'%(k,show(t),e,k,b.hex(),r.getrandbits(60)))
        main.append('    c%d()'%k); k+=1
    h=HELP.replace('LIMIT','20' if small else '400').replace('ROUNDS','12' if small else '3000')
    return h+'\n'.join(g.decls)+'\n'+'\n'.join(out)+'\nfn main() needs Alloc, Out {\n'+'\n'.join(main)+'\n    Out.println("done")\n}\n'
def one(seed):
    small=seed%3==2; p=f'{W}/{seed}'; open(p+'.dream','w').write(program(seed,small))
    ways=[[D,'run','--interp',p+'.dream']] if small else [[D,'build',('--debug','--release')[seed%3],'-j','1','--no-cache','-o',p,p+'.dream'],[p]]
    for w in ways:
        try: q=subprocess.run(w,capture_output=True,text=True,timeout=120)
        except subprocess.TimeoutExpired: return seed,'TIMEOUT'
        if q.returncode: return seed,(q.stdout+q.stderr)[:700]
    if q.stdout.strip()!='done': return seed,q.stdout[:700]
    for x in (p,p+'.dream'):
        if os.path.exists(x): os.remove(x)
if len(sys.argv)!=3: sys.exit('usage: pack.py FIRST_SEED COUNT')
a,n=int(sys.argv[1]),int(sys.argv[2])
with ThreadPoolExecutor(int(os.environ.get('JOBS','8'))) as ex: res=[x for x in ex.map(one,range(a,a+n)) if x]
print(len(res),'bad of',n)
for x in res[:6]: print(*x)
if res: print('programs kept in',W)
sys.exit(bool(res))
