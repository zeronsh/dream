import os
import random
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

D, seed, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
KEEP = os.environ.get('DREAM_FUZZ_KEEP') or '/tmp/dreamfuzz-handed-out'
r=random.Random(seed)
T=[("Vec<u64>","many(i % 7)","v.len"),("String","\"text {i}\".to_string()","v.len"),("Vec<String>","texts(i % 5)","v.len"),("Item","item(i % 4)","v.all.len + v.name.len"),("Option<String>","some(i)","1"),("(String, Vec<u64>)","(\"a {i}\".to_string(), many(i % 3))","v.0.len + v.1.len")]
HEAD='''use std.lock.Lock
struct Item { name: String, all: Vec<String> }
fn many(n: usize) -> Vec<u64> needs Alloc { var v: Vec<u64> = []; for i in 0..n { v.push(i as u64) }; v }
fn texts(n: usize) -> Vec<String> needs Alloc { var v: Vec<String> = []; for i in 0..n { v.push("part {i} of {n}".to_string()) }; v }
fn item(n: usize) -> Item needs Alloc { Item { name: "item {n}".to_string(), all: texts(n) } }
fn some(n: usize) -> Option<String> needs Alloc { if n % 2 == 0 { Some("some {n}".to_string()) } else { None } }
'''
def takes(k,t,w):
    get="c.receive() else { None }"
    b=r.choice([f"let o = {get}; if o is Some(v) {{ {w} }} else {{ 0 }}",f"let o = {get}; if move o is Some(v) {{ {w} }} else {{ 0 }}",f"let o = {get}; match o {{ Some(v) => {w}, None => 0 }}",f"let o = {get}; match move o {{ Some(v) => {{ let v = move v; {w} }}, None => 0 }}",f"let o = {get}; if move o is Some(v) {{ if n % 2 == 0 {{ return 1 }}; {w} }} else {{ 0 }}",f"let v = ({get}) else {{ return 0 }}; {w}",f"let v = ({get}) else {{ return 0 }}; if n % 3 == 0 {{ return back{k}(move v) }}; {w}"])
    return f"fn back{k}(move v: {t}) -> usize {{ {w} }}\nfn take{k}(c: Channel<{t}>, n: usize) -> usize\n    needs Io\n{{ {b} }}\n"
def pops(k,t,w):
    b=r.choice([f"if l.change(|mut p| p.pop()) is Some(v) {{ {w} }} else {{ 0 }}",f"let o = l.change(|mut p| {{ p.pop() }}); if move o is Some(v) {{ {w} }} else {{ 0 }}",f"l.change(|mut p| {{ if p.pop() is Some(v) {{ {w} }} else {{ 0 }} }})",f"l.change(|mut p| {{ let n = p.len; p.clear(); n }})",f"match l.change(|mut p| p.pop()) {{ Some(v) => {w}, None => n }}"])
    return f"fn pop{k}(l: Lock<Vec<{t}>>, n: usize) -> usize {{ {b} }}\n"
def body(k,t,mk,ind,deep=0):
    p="    "*ind
    s=f"{p}let c{deep} = Channel<{t}>.new(4)\n{p}let l{deep} = Lock<Vec<{t}>>.new([])\n{p}for i in 0..{r.randint(5,20)}usize {{\n"
    q=p+"    "
    for _ in range(r.randint(2,5)):
        x=r.randint(0,deep)
        s+=r.choice([f"{q}c{deep}.send({mk}) else {{}}; sum += take{k}(c{deep}, i)\n",f"{q}{{ let x = {mk}; l{deep}.change(|mut p| p.push(move x)) }}\n{q}sum += pop{k}(l{deep}, i)\n",f"{q}sum += pop{k}(l{x}, i)\n",f"{q}sum += twice(|| pop{k}(l{x}, i))\n"])
    s+=f"{p}}}\n"
    if deep<2:
        s+=f"{p}{{\n{p}    provide Alloc = {r.choice(['Heap {}','Heap {}','Arena.new(4096)'])}\n{body(k,t,mk,ind+1,deep+1)}{p}}}\n"
        s+=f"{p}sum += pop{k}(l{deep}, 1)\n"
    return s
bad=0;ok=0;ref=0;leak=0
os.makedirs(KEEP,exist_ok=True)
for j in range(n):
    s=HEAD+"fn twice(f: fn() -> usize) -> usize { f() + f() }\n"
    k=0;t,mk,w=r.choice(T)
    s+=takes(k,t,w)+pops(k,t,w)
    s+="test \"it\" {\n    provide Alloc = Heap {}\n    var sum = 0usize\n"+body(k,t,mk,1)+"    print_sum(sum)\n}\nfn print_sum(n: usize) { expect_it(n < 100000000) }\nfn expect_it(b: bool) { if !b { panic(\"no\") } }\n"
    f=f'{KEEP}/p{seed+j}.dream';open(f,'w').write(s)
    said=subprocess.run([D,'check','--leaks',f],capture_output=True,text=True); o=said.stdout+said.stderr
    if 'error' in o: ref+=1; print(f,[x for x in o.split('\n') if 'error' in x][:1]); continue
    x=subprocess.run([D,'test','--no-cache',f],capture_output=True,text=True); y=x.stdout+x.stderr
    if x.returncode==0: ok+=1; os.remove(f)
    elif 'never given back' in y:
        leak+=1; print(f,'LEAK','told' if 'W0526' in o else 'silent')
    else: bad+=1; print(f,'BAD',y[:300])
print(dict(ok=ok,refused=ref,leak=leak,bad=bad))
sys.exit(bad > 0 or leak > 0)
