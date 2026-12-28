import random,sys,subprocess,os,pathlib,tempfile
from concurrent.futures import ThreadPoolExecutor
os.environ.setdefault('DREAM_VERIFY', '1')
D=os.environ.get('DREAM') or str(pathlib.Path(__file__).resolve().parents[2]/'target/fastrel/dream'); W=os.environ.get('DREAM_FUZZ_KEEP') or tempfile.mkdtemp(prefix='dream-iterators-'); os.makedirs(W,exist_ok=True)
def w(x): return (x+2**63)%2**64-2**63
class G:
    def __init__(s,r): s.r=r; s.n=0
    def src(s,d):
        r=s.r; k=r.choice([0,1,2,3,4,5,8,9]+([6,7] if d>0 else []))
        if k==0: return 'xs.iter()',lambda e:list(e['xs'])
        if k==1: return 'ys.iter()',lambda e:list(e['ys'])
        if k==2:
            a,b=r.randrange(-3,4),r.randrange(-3,9); return f'(({a})..{b}i64).iter()',lambda e:list(range(a,b))
        if k==3:
            a=r.randrange(2,4); return f'evens({a}, xs)',lambda e:[x for x in e['xs'] if x%a==0]+[e['xs'].__len__()]
        if k==4: return 'xs.rev()',lambda e:list(e['xs'])[::-1]
        if k==5: return 'walk(3, k)',lambda e:walk(3,e['k'])
        if k==9:
            a,b=r.randrange(2,4),r.randrange(-3,4); return f'named({a}, {b}, xs)',lambda e:[x+(1 if x>b else 0) for x in e['xs'] if x%a!=0 or x>b]
        if k==8:
            c=r.randrange(4); return f'tree({c}, k, xs, open)',lambda e:tree(c,e['k'],e['xs'])
        a,fa=s.chain(d-1);b,fb=s.chain(d-1)
        return f'{a}.chain({b})',lambda e:fa(e)+fb(e)
    def chain(s,d):
        t,f=s.src(d)
        for _ in range(s.r.randrange(4)): t,f=s.ad(t,f,d)
        return t,f
    def ad(s,t,f,d):
        r=s.r;k=r.randrange(30);c=r.randrange(1,5)
        if k==0: return f'{t}.map(|x| x *% {c} +% k)',lambda e:[w(x*c+e['k']) for x in f(e)]
        if k==1: return f'{t}.filter(|x| x & {c} != 0)',lambda e:[x for x in f(e) if x&c]
        if k==2: return f'{t}.skip({c})',lambda e:f(e)[c:]
        if k==3: return f'{t}.take({c+1})',lambda e:f(e)[:c+1]
        if k==4: return f'{t}.step_by({c})',lambda e:f(e)[::c]
        if k==5: return f'{t}.enumerate().map(|p| p.1 ^ p.0 as i64)',lambda e:[x^i for i,x in enumerate(f(e))]
        if k==6 and d>0:
            u,g=s.chain(d-1); return f'{t}.zip({u}).map(|p| p.0 -% p.1)',lambda e:[w(a-b) for a,b in zip(f(e),g(e))]
        if k==7: return f'{t}.flat_map(|x| (x..x +% (x & {c})).iter())',lambda e:[y for x in f(e) for y in range(x,w(x+(x&c)))]
        if k==16: return f'{t}.flat_map(|x| (0..x & {c}).iter().map(|j| x *% j +% k).filter(|y| y != x))',lambda e:[y for x in f(e) for y in [w(x*j+e['k']) for j in range(x&c)] if y!=x]
        if k==8: return f'{t}.dedup()',lambda e:dd(f(e))
        if k==9: return f'{t}.take_while(|x| x % 7 != {c})',lambda e:tw(f(e),c)
        if k==10: return f'{t}.skip_while(|x| x & {c} == 0)',lambda e:sw(f(e),c)
        if k==11: return f'{t}.scan(0i64, |mut s, x| {{ s = s +% x; if s & 63 == 61 {{ None }} else {{ Some(s) }} }})',lambda e:sc(f(e))
        if k==12: return f'pairs({t})',lambda e:prs(f(e))
        if k==13: return f'{t}.peekable()',f
        if k==14: return f'{t}.filter_map(|x| if x & 1 == 0 {{ Some(x +% {c}) }} else {{ None }})',lambda e:[w(x+c) for x in f(e) if not x&1]
        if k==18: return f'{t}.step_by((k & 7) as usize + {c})',lambda e:f(e)[::(e['k']&7)+c]
        if k==19: return f'{t}.skip((k & 7) as usize + {c})',lambda e:f(e)[(e['k']&7)+c:]
        if k==21: return f'guarded({t}, open)',f
        if k==22: return f'between({t}, {c}, open)',lambda e:bt(f(e),c)
        if k==23: return f'{t}.flat_map(|x| guarded((0..x & {c}).iter(), open))',lambda e:[y for x in f(e) for y in range(x&c)]
        if k==24: return f'{t}.flat_map(|x| {{ let row = [x, k, {c}, x ^ k]; (0..{c}usize).iter().map(|i| row[i] +% k) }})',lambda e:[w(y+e['k']) for x in f(e) for y in [x,e['k'],c,x^e['k']][:c]]
        if k==25: return f'{t}.flat_map(|x| {{ let (a, b, c, d, e, f, g) = (x, k, x ^ {c}, x +% k, k ^ {c}, x *% {c}, x -% k); (0..{c}i64).iter().map(|i| a *% i +% b ^ c +% d ^ e +% f ^ g) }})',lambda e:[y for x in f(e) for y in many(x,e['k'],c)]
        if k==26: return f'handed({t}, k, {c}, k ^ {c}, k +% {c}, k *% {c}, k -% {c}, xs)',lambda e:[w(w(w(w(x*e['k'])+c)+w(e['k']^c)+w(e['k']+c)+w(e['k']*c)+w(e['k']-c))+len(e['xs'])) for x in f(e)]
        if k==27: return f'{t}.map(|x| (x, [x, k])).flat_map(|(x, two)| (0..2usize).iter().map(|i| two[i] ^ x))',lambda e:[y for x in f(e) for y in (0,e['k']^x)]
        if k==28: return f'staged({t}, open)',lambda e:[y for x in f(e) for y in ([x] if x&1 else [x,x^1])]
        if k==29: return f'{t}.flat_map(|x| tree(x & 1, x, xs, open))',lambda e:[y for x in f(e) for y in tree(x&1,x,e['xs'])]
        if k==20: return f'picked({t}, {c})',lambda e:pk(f(e),c)
        if k==15: return f'{t}.inspect(|x| {{ seen = seen +% x }})' if False else f'sums({t})',lambda e:sm(f(e))
        return f'bounded({t}, {c*5})',lambda e:bd(f(e),c*5)
def walk(d,k): return [k] if d==0 else walk(d-1,w(k*2))+[d]+walk(d-1,w(k*2+1))
def tree(d,k,xs): return [k]+([w(x+d) for x in tree(d-1,w(k*2),xs)]+[x for x in tree(d-1,w(k*2+1),xs) if x&3] if d>0 else [])+([xs[d]^k^d] if len(xs)>d else [])
def dd(l): return [x for i,x in enumerate(l) if i==0 or l[i-1]!=x]
def tw(l,c):
    o=[]
    for x in l:
        if rem(x,7)==c: break
        o.append(x)
    return o
def rem(a,b): return abs(a)%b*(1 if a>=0 else -1)
def sw(l,c):
    for i,x in enumerate(l):
        if x&c: return l[i:]
    return []
def sc(l):
    o=[];s=0
    for x in l:
        s=w(s+x)
        if s&63==61: break
        o.append(s)
    return o
def many(x,k,c): return [w(w(x*i)+k)^w((x^c)+w(x+k))^w((k^c)+w(x*c))^w(x-k) for i in range(c)]
def prs(l): return [w(l[i]*3+l[i+1]) for i in range(0,len(l)-1,2)]
def pk(l,c): return l[c:c+1]
def bt(l,c):
    o=[]
    for x in l:
        o.append(x)
        if x&7==c: break
        o.append(c)
    return o
def sm(l):
    s=0;o=[]
    for x in l: s=w(s+x);o.append(s)
    return o+[len(l)]
def bd(l,c):
    o=[]
    for x in l:
        if x>c*100: return o+[-1]
        o+= [x] if x&1 else [x,w(x+c)]
    return o
PRE='''use std.sync.Atomic

fn named(n: i64, b: i64, xs: [i64]) -> Iter<i64> {
    let above = |x: i64| x > b
    let ok = |x: i64| x % n != 0 || above(x)
    xs.iter().filter(|x| ok(x)).map(|x| if above(x) { x + 1 } else { x })
}
fn evens(d: i64, xs: [i64]) -> Iter<i64> {
    for x in xs { if x % d == 0 { yield x } }
    yield xs.len as i64
}
fn walk(d: i64, k: i64) -> Iter<i64> {
    var stack = [0i64; 16]
    var level = [0i64; 16]
    var n = 1usize
    stack[0] = k
    level[0] = d
    while n > 0 && n <= 16 {
        n -= 1
        let at = stack[n]
        let l = level[n]
        if l <= 0 { yield if l == 0 { at } else { -l } }
        else {
            if n + 3 > 16 { return }
            stack[n] = at *% 2 +% 1
            level[n] = l - 1
            level[n + 1] = -l
            stack[n + 2] = at *% 2
            level[n + 2] = l - 1
            n += 3
        }
    }
}
fn pairs(move it: Iter<i64>) -> Iter<i64> {
    var rest = move it
    while rest.next() is Some(a) {
        let b = rest.next() else { return }
        yield a *% 3 +% b
    }
}
fn through(move it: Iter<i64>, f: fn(i64) -> i64) -> Iter<i64> { (move it).map(|x| f(x)) }
fn handed(move it: Iter<i64>, a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, xs: [i64]) -> Iter<i64> {
    through(move it, |x| x *% a +% b +% c +% d +% e +% f +% xs.len as i64)
}
fn picked(move it: Iter<i64>, n: usize) -> Iter<i64> {
    if it.nth(n) is Some(x) { yield x }
}
fn guarded(move it: Iter<i64>, open: Atomic<i64>) -> Iter<i64> {
    open.add(1)
    defer open.add(-1)
    for x in move it {
        open.add(3)
        defer open.add(-3)
        yield x
    }
}
fn between(move it: Iter<i64>, c: i64, open: Atomic<i64>) -> Iter<i64> {
    var inner = guarded(move it, open)
    while inner.next() is Some(x) {
        open.add(5)
        defer open.add(-5)
        yield x
        if x & 7 == c { return }
        yield c
    }
}
fn still_wanted(open: Atomic<i64>) {
    if open.load() >= 1 << 40 { panic("it runs on after it was left") }
}
fn staged(move it: Iter<i64>, open: Atomic<i64>) -> Iter<i64> {
    var rest = move it
    while rest.next() is Some(x) {
        yield x
        still_wanted(open)
        open.add(9)
        defer open.add(-9)
        if x & 1 == 0 {
            yield x ^ 1
            still_wanted(open)
        }
    }
}
fn tree(d: i64, k: i64, xs: [i64], open: Atomic<i64>) -> Iter<i64>
    needs Alloc
{
    let row: Vec<i64> = [k, d, k ^ d]
    yield row[0]
    still_wanted(open)
    open.add(11)
    defer open.add(-11)
    if d > 0 {
        for x in tree(d - 1, k *% 2, xs, open) { yield x +% row[1] }
        for x in tree(d - 1, k *% 2 +% 1, xs, open).filter(|x| x & 3 != 0) { yield x }
    }
    still_wanted(open)
    if xs.len as i64 > d { yield xs[d as usize] ^ row[2] }
    still_wanted(open)
}
fn sums(move it: Iter<i64>) -> Iter<i64> {
    var s = 0
    var n = 0
    for x in move it {
        defer n += 1
        s = s +% x
        yield s
    }
    yield n
}
fn bounded(move it: Iter<i64>, c: i64) -> Iter<i64> {
    for x in move it {
        if x > c * 100 {
            yield -1
            return
        }
        yield x
        if x & 1 == 0 { yield x +% c }
    }
}
fn left(move it: Iter<i64>, k: i64, open: Atomic<i64>) -> i64 {
    var h = 7
    for (i, x) in it.enumerate() {
        if i as i64 == k & 7 {
            open.add(1 << 40)
            break
        }
        h = (h ^ x) *% 31
    }
    h
}
fn held(move it: Iter<i64>) -> i64 {
    var h = 7
    var i = move it
    if i.next() is Some(x) { h = h ^ x }
    for x in move i { h = (h ^ x) *% 31 }
    h
}
@noinline
fn pulled(mut it: Iter<i64>) -> Option<i64> { it.next() }
fn asked(move it: Iter<i64>) -> i64 {
    var h = 7
    var i = move it
    var ended = 0
    while ended < 3 {
        if pulled(mut i) is Some(x) {
            if ended > 0 { return -1 }
            h = (h ^ x) *% 31
        } else {
            ended += 1
        }
    }
    h
}
'''
def hsh(l):
    h=7
    for i,x in enumerate(l): h=(h^x) if i==0 else w((h^x)*31)
    return h
def lft(l,k):
    h=7
    for i,x in enumerate(l):
        if i==k&7: return h
        h=w((h^x)*31)
    return h
def fold(l):
    h=7
    for x in l: h=w((h^x)*31)
    return h
def one(seed):
    r=random.Random(seed);g=G(r);body=PRE;exp=[];main='';envs=[]
    for _ in range(3):
        n=r.choice([0,1,2,5,9,17]);envs.append(dict(xs=[r.randrange(-20,200) for _ in range(n)],ys=[r.randrange(0,6) for _ in range(r.choice([0,3,8,12]))],k=r.randrange(-5,6)))
    for i in range(12):
        while 1:
            t,f=g.chain(2)
            if all(len(f(e))<5000 for e in envs): break
        body+=f'@noinline\nfn f{i}(xs: [i64], ys: [i64], k: i64) -> i64\n    needs Alloc\n{{\n    let open = Atomic.new(0)\n    let got = {t}.fold(7, |a, x| (a ^ x) *% 31)\n    got +% open.load() *% 1000003\n}}\n'
        body+=f'@noinline\nfn g{i}(xs: [i64], ys: [i64], k: i64) -> i64\n    needs Alloc\n{{\n    let open = Atomic.new(0)\n    let got = held({t})\n    got +% open.load() *% 1000003\n}}\n'
        body+=f'@noinline\nfn e{i}(xs: [i64], ys: [i64], k: i64) -> i64\n    needs Alloc\n{{\n    let open = Atomic.new(0)\n    let got = left({t}, k, open)\n    got +% (open.load() & (1 << 40) - 1) *% 1000003\n}}\n'
        body+=f'@noinline\nfn a{i}(xs: [i64], ys: [i64], k: i64) -> i64\n    needs Alloc\n{{\n    let open = Atomic.new(0)\n    let got = asked({t})\n    got +% open.load() *% 1000003\n}}\n'
        for e in envs:
            a=lambda l:('['+', '.join(f'{x}' for x in l)+']') if l else 'none'
            c=f'{a(e["xs"])}, {a(e["ys"])}, {e["k"]}'
            main+=f'    Out.println("{{f{i}({c})}} {{g{i}({c})}} {{e{i}({c})}} {{a{i}({c})}}")\n'; exp.append(f'{fold(f(e))} {hsh(f(e))} {lft(f(e),e["k"])} {fold(f(e))}')
    p=f'{W}/{seed}';open(p+'.dream','w').write(body+'fn main()\n    needs Out, Alloc\n{\n    let none: [i64; 0] = []\n'+main+'}\n')
    for m in ('--debug','--release'):
        b=subprocess.run([D,'build',m,'-j','1','--no-cache','-o',p+m,p+'.dream'],capture_output=True,text=True)
        if b.returncode and 'a `Peekable` that holds one is not part of this compiler yet' in b.stderr:
            os.remove(p+'.dream')
            return 'rejected'
        if b.returncode: return seed,m,'BUILD '+(b.stderr[:700])
        try: q=subprocess.run([p+m],capture_output=True,text=True,timeout=20)
        except subprocess.TimeoutExpired: return seed,m,'TIMEOUT'
        out=q.stdout.split('\n')[:-1]
        if q.returncode or out!=exp:
            bad=[(i//3,i%3,a,b) for i,(a,b) in enumerate(zip(out,exp)) if a!=b][:2]
            return seed,m,f'rc {q.returncode} {bad} {q.stderr[:200]}'
        os.remove(p+m)
    os.remove(p+'.dream')
if len(sys.argv)!=3: sys.exit('usage: iterators.py FIRST_SEED COUNT')
a,n=int(sys.argv[1]),int(sys.argv[2])
with ThreadPoolExecutor(int(os.environ.get("JOBS") or 8)) as ex: res=[x for x in ex.map(one,range(a,a+n)) if x]
rejected=res.count('rejected');res=[x for x in res if x!='rejected']
print(len(res),'bad and',rejected,'rejected of',n)
for x in res[:6]: print(*x)
if res: print('programs kept in',W)
sys.exit(bool(res))
