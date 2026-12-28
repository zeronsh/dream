import sys; sys.path.pop(0)
import os
os.environ.setdefault('DREAM_VERIFY', '1')
import math,os,pathlib,random,struct,subprocess,tempfile

sys.set_int_max_str_digits(0)
HERE=pathlib.Path(__file__).resolve()
DREAM=os.environ.get('DREAM') or str(HERE.parents[2]/'target/fastrel/dream')
W=1<<64
SIZES=[1,1,1,2,2,3,4,5,7,8,9,15,16,17,31,32,33]
EDGES=[27,28,29,43,44,45,49,50,51,55,56,57,63,64,65,99,100,101,127,128,129,239,240,241,299,300,301,511,512,513]
WIDE=os.environ.get('WIDE')
DIGITS='0123456789abcdefghijklmnopqrstuvwxyz'

def natural(r,most):
    kind=r.randrange(12); n=r.choice(SIZES) if r.random()<.8 or most<34 else r.choice([e for e in EDGES if e<=most]) if r.random()<.7 else r.randrange(1,most+1)
    n=min(n,most); bits=64*n-r.choice([0,0,1,2,31,32,33,63])
    if kind==0: return (1<<bits)-1
    if kind==1: return 1<<bits
    if kind==2: return (1<<bits)+r.choice([1,W-1,W,W*W-1]) 
    if kind==3: return ((1<<bits)-1)^(1<<r.randrange(max(bits,1)))
    if kind==4: return sum(r.choice([0,W-1,1,W>>1,(W>>1)-1])<<64*i for i in range(n))
    if kind==5: return r.randrange(0,300)
    if kind==6:
        x=0; at=0
        while at<bits: k=r.randrange(1,130); x|=((1<<k)-1)*r.randrange(2)<<at; at+=k
        return x&((1<<bits)-1)
    if kind==7: return r.getrandbits(32)<<max(bits-32,0)
    return r.getrandbits(max(bits,1))

def line(c): return ' '.join([str(c[0])]+['%x'%v for v in c[1:-1]]+[str(c[-1])])

def small(r):
    k=r.randrange(6)
    return [0,W-1,1<<r.randrange(64),r.randrange(1000),(1<<r.randrange(1,65))-1,r.getrandbits(64)][k]

def text(x,base):
    if x<0: return '-'+text(-x,base)
    if base==16: return '%x'%x
    if base==10: return str(x)
    if x==0: return '0'
    out=[]
    while x: x,d=divmod(x,base); out.append(DIGITS[d])
    return ''.join(reversed(out))

def root(x,k):
    if x<2 or k==1: return x
    if k==2: return math.isqrt(x)
    y=1<<(x.bit_length()//k+1)
    while True:
        z=((k-1)*y+x//y**(k-1))//k
        if z>=y: return y
        y=z

def shorter(a,b): return (abs(a)//abs(b))*(1 if (a<0)==(b<0) else -1)

def expected(kind,a,b,k):
    o=[]
    if kind=='plain':
        o+=[a+b,abs(a-b),a*b,a*a,a&b,a|b,a^b]
        if b: o+=divmod(a,b)
        o.append('<' if a<b else '=' if a==b else '>')
    elif kind=='small':
        o+=[a+k,a*k]
        if k: o+=[a//k,('d',a%k)]
        c=k%700
        o+=[b+a*k,a<<c,a>>c,('d',a.bit_length()),('d',a.bit_count()),('d',a>>c&1)]
        if a: o.append(('d',(a&-a).bit_length()-1))
        o.append(a|1<<c if k&1024 else a&~(1<<c))
    elif kind=='wise':
        g=math.gcd(a,b); o+=[g,a*b//g if g else 0]
        if b>1:
            o.append(pow(a,-1,b) if g==1 else 'none'); e=a>>k%64
            o.append(pow(a,k if e.bit_length()>300 else e,b))
    elif kind=='roots':
        s=math.isqrt(a); o+=[s,root(a,k%9+1),'square' if s*s==a else 'no']
        if a.bit_length()<2000: o.append(a**(k%12))
    elif kind=='texts':
        base=k%35+2; o+=[text(a,base),str(a),('d',(a.bit_length()+7)//8)]
        try: f=float(a)
        except OverflowError: f=math.inf
        o.append(('d',struct.unpack('<Q',struct.pack('<d',f))[0]))
        if f!=math.inf: o.append(int(f))
    else:
        x=-a if k&1 else a; y=-b if k&2 else b
        o+=[x+y,x-y,x*y]
        if y: q=shorter(x,y); o+=[q,x-q*y,x//y,x%y,x%b]
        w=k>>2
        if not k&8: pass
        else: w=-w
        o+=[x+w,x-w,x*w]
        if w: q=shorter(x,w); o+=[q,x-q*w]
        s=k%130
        o+=['<' if x<y else '=' if x==y else '>',-x,str(x),x<<s,x>>s]
    return ' '.join(v if isinstance(v,str) else str(v[1]) if isinstance(v,tuple) else text(v,16) for v in o)

def fixed(n,a,b,m,k):
    n=int(n); T=1<<64*n; c=k&1; o=[]
    s=a+b+c; d=a-b-c; o+=[s%T,('d',s>=T),d%T,('d',d<0)]
    if a+b>=T: o.append('over')
    if a<b: o.append('under')
    p=a*b; o+=[p%T,p//T]
    if p>=T: o.append('over')
    p=a*k; o+=[p%T,('d',p//T)]
    if b: o+=divmod(a,b)
    y=k%(64*n)
    o+=[a&b,a|b,a^b,T-1-a,(a<<y)%T,a>>y,('d',a.bit_length()),('d',(a&-a).bit_length()-1 if a else 64*n),('d',a.bit_count()),('d',a>>y&1)]
    o+=['<' if a<b else '=' if a==b else '>',('d',a<b),('d',a==b),('d',a==0)]
    f=not((a<b or b==0) and k&2==0)
    o+=[a if f else b]+([b,a] if f else [a,b])
    if m: o+=[a*b%m,(a+b)%m,(a-b)%m,a*b%m]
    o+=[str(a),text(a,k%35+2)]
    return ' '.join(v if isinstance(v,str) else str(int(v[1])) if isinstance(v,tuple) else text(v,16) for v in o)

def related(r,a,b):
    k=r.randrange(10)
    if k==0: return a,a
    if k==1: return a,a+r.choice([1,W-1,W])
    if k==2: return a*b,b
    if k==3: return a*b+r.choice([1,max(b-1,0)]),b
    if k==4: return max(a*b-1,0),b
    if k==5: c=r.getrandbits(100); return a*c,b*c
    return a,b

def part(job):
    program,seed,count,most=job; r=random.Random(seed); cases=[]
    for _ in range(count if WIDE else 0):
        n=r.choice([1,2,3,4,4,5,6,7,8,16,33]); T=1<<64*n
        a,b=related(r,natural(r,n),natural(r,n)); cases.append((n,a%T,b%T,natural(r,n)%T,small(r)))
    for _ in range(0 if WIDE else count):
        kind=r.choice(['plain','plain','plain','small','small','below','below','wise','roots','texts'])
        top=min(most,40) if kind=='wise' else min(most,130) if kind in('roots','texts') else most
        a,b=related(r,natural(r,top),natural(r,top)); cases.append((kind,a,b,small(r)))
    q=subprocess.run([program],input=''.join(line(c)+'\n' for c in cases),capture_output=True,text=True)
    lines=q.stdout.split('\n')
    if q.returncode or len(lines)!=len(cases)+1:
        at=min(len(lines)-1,len(cases)-1); return f'seed {seed}: rc {q.returncode}, {q.stderr[:300]} at {line(cases[at])}'[:3000]
    for c,l in zip(cases,lines):
        w=fixed(*c) if WIDE else expected(*c)
        if w.split()!=l.split():
            u,v=w.split(),l.split(); i=next((i for i,(p,q) in enumerate(zip(u,v)) if p!=q),-1)
            return f'seed {seed}: {line(c)}\n result {i}: {v[i]}\n but {u[i]}'[:4000]

if __name__=='__main__':
    if len(sys.argv)<3: sys.exit('usage: big.py FIRST_SEED COUNT [MOST_LIMBS] [JOBS], a thousand cases for each seed; WIDE=1 for std.wide')
    first,count=int(sys.argv[1]),int(sys.argv[2]); most=int(sys.argv[3]) if len(sys.argv)>3 else 130; jobs=int(sys.argv[4]) if len(sys.argv)>4 else os.cpu_count()
    program=os.environ.get('PROGRAM')
    if not program:
        program=tempfile.mkdtemp(prefix='dream-big-')+'/big'
        subprocess.run([DREAM,'build','-O','-o',program,str(HERE.with_name('wide.dream' if WIDE else 'big.dream'))],check=True)
    from multiprocessing import Pool
    with Pool(jobs) as p: bad=[x for x in p.imap_unordered(part,[(program,s,1000,most) for s in range(first,first+count)]) if x]
    print(len(bad),'bad of',count*1000)
    for x in bad[:6]: print(x)
    sys.exit(bool(bad))
