import collections
import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP", ROOT / "target/by_hand"))
HEAD = """@trusted

use std.alloc.{Alloc, Heap}
use std.intrinsics.dispose

struct Shelf { names: Vec<String> = [], last: String? = None }
struct Room { a: Shelf, b: Vec<Shelf>, c: String }
enum Kind { One(Shelf), Many(Vec<Shelf>), Text { s: String }, Not }

fn shelf(n: usize) -> Shelf
    needs Alloc
{
    var s = Shelf {}
    for i in 0..n { s.names.push("book {i}") }
    if n % 2 == 0 { s.last = Some("last {n}") }
    s
}
fn shelves(n: usize) -> Vec<Shelf>
    needs Alloc
{
    var v: Vec<Shelf> = []
    for i in 0..n { v.push(shelf(i)) }
    v
}
fn use_it(s: str) -> usize { s.len }
fn lend<T, R>(x: T, act: fn(T) -> R) -> R { act(x) }
fn lend_mut<T, R>(mut x: T, act: fn(mut T) -> R) -> R { act(mut x) }
fn lend_all<T>(x: [T], act: fn(T)) { for y in x { act(y) } }
fn own(act: fn(Shelf))
    needs Alloc
{
    let s = shelf(3)
    act(s)
    let t = shelf(2)
    if t.names.len != 2 { panic("not mine") }
}
fn own_lent_on(act: fn(Shelf))
    needs Alloc
{
    let s = shelf(4)
    lend(s, act)
    own(act)
}
struct Hook { act: move fn(Shelf) }
fn through(s: Shelf, hook: Hook) { (hook.act)(s) }
fn free_shelf(s: Shelf)
    needs Alloc
{ dispose(s) }
fn free_any<T>(s: T)
    needs Alloc
{ dispose(s) }
fn free_list(v: [Shelf])
    needs Alloc
{
    for x in v { free_shelf(x) }
}
impl Shelf {
    fn close(mut self)
        needs Alloc
    { dispose(self) }
}
trait Closes {
    fn shut(self)
        needs Alloc
}
impl Closes for Shelf {
    fn shut(self)
        needs Alloc
    { free_shelf(self) }
}
impl Closes for String {
    fn shut(self)
        needs Alloc
    { free_any(self) }
}
"""
def gen(r):
    helpers=[]; k=[0]
    def name(p): k[0]+=1; return f"{p}{k[0]}"
    def helper(depth,ty):
        n=name("h"); body=give(depth-1,ty,"x",1,True)
        helpers.append(f"fn {n}(x: {ty}, at: usize)\n    needs Alloc\n{{\n    if at == 77 {{ return }}\n{body}}}\n"); return n
    def give(depth,ty,e,ind,inner=False):
        p="    "*ind; c=[]
        if ty=="Shelf": c+=[f"{p}free_shelf({e})\n",f"{p}{e}.shut()\n"]
        if ty=="String": c+=[f"{p}{e}.shut()\n"]
        c+=[f"{p}free_any({e})\n"]
        if depth<=0: return r.choice(c)
        def h():
            n=helper(depth,ty); return f"{p}{n}({e}, {r.randrange(9)})\n"
        def cl():
            b=give(depth-1,ty,"y",ind+1); return f"{p}lend({e}, |y| {{\n{b}{p}}})\n"
        def alias():
            v=name("w"); return f"{p}if {e_len(ty,e)} < 1000 {{\n{give(depth-1,ty,e,ind+1)}{p}}}\n"
        def part():
            if ty=="Room": return give(depth-1,"Shelf",e+".a",ind)+give(depth-1,"Vec<Shelf>",e+".b",ind)+give(depth-1,"String",e+".c",ind)
            if ty=="Kind":
                a,b,s=name("a"),name("b"),name("s")
                q="    "*(ind+1)
                return f"{p}match {e} {{\n{q}One({a}) => {{\n{give(depth-1,'Shelf',a,ind+2)}{q}}}\n{q}Many({b}) => {{\n{give(depth-1,'Vec<Shelf>',b,ind+2)}{q}}}\n{q}Text {{ s: {s} }} => {{\n{give(depth-1,'String',s,ind+2)}{q}}}\n{q}Not => {{}}\n{p}}}\n"
            if ty=="Shelf?":
                a=name("a"); return f"{p}if {e} is Some({a}) {{\n{give(depth-1,'Shelf',a,ind+1)}{p}}}\n"
            if ty=="(Shelf, String)": return give(depth-1,"Shelf",e+".0",ind)+give(depth-1,"String",e+".1",ind)
            return h()
        def named():
            f=name("f"); b=give(depth-1,ty,"y",ind+1)
            return r.choice([f"{p}let {f} = |y: {ty}| {{\n{b}{p}}}\n{p}{f}({e})\n",f"{p}lend({e}, |y| free_any(y))\n",f"{p}let {f} = |y: {ty}| free_any(y)\n{p}lend({e}, {f})\n"]+([f"{p}let {f} = free_shelf\n{p}{f}({e})\n",f"{p}lend({e}, free_shelf)\n"] if ty=="Shelf" else [])+([f"{p}lend_all({e}, free_shelf)\n",f"{p}lend_all({e}, |y| {{\n{give(depth-1,'Shelf','y',ind+1)}{p}}})\n"] if ty=="Vec<Shelf>" else []))
        def item():
            n,f=name("i"),name("f")
            helpers.append(f"fn {n}(x: {ty})\n    needs Alloc\n{{\n{give(depth-1,ty,'x',1)}}}\n")
            return r.choice([f"{p}let {f} = {n}\n{p}{f}({e})\n",f"{p}let {f} = {n}\n{p}lend({e}, {f})\n",f"{p}lend({e}, {n})\n"])
        def hook():
            if ty!="Shelf" or inner: return cl()
            f=name("k"); return f"{p}let {f} = Hook {{ act: move |y: Shelf| free_shelf(y) }}\n{p}"+r.choice([f"through({e}, {f})\n",f"({f}.act)({e})\n"])
        def bound():
            v=name("m"); return f"{p}match {e} {{ {v} => {{\n{give(depth-1,ty,v,ind+1)}{p}}} }}\n"
        return r.choice([h,h,cl,part,part,alias,named,named,item,hook,bound])()
    def e_len(ty,e): return {"Shelf":f"{e}.names.len","String":f"use_it({e})","Vec<Shelf>":f"{e}.len","Room":f"{e}.b.len"}.get(ty,"1")
    mk={"Shelf":lambda:f"shelf({r.randrange(5)})","String":lambda:f'"text {{{r.randrange(99)}}}".to_string()',"Vec<Shelf>":lambda:f"shelves({r.randrange(5)})"}
    mk["Room"]=lambda:f"Room {{ a: {mk['Shelf']()}, b: {mk['Vec<Shelf>']()}, c: {mk['String']()} }}"
    mk["Kind"]=lambda:r.choice([f"One({mk['Shelf']()})",f"Many({mk['Vec<Shelf>']()})",f"Text {{ s: {mk['String']()} }}","Not"])
    mk["Shelf?"]=lambda:r.choice([f"Some({mk['Shelf']()})",f"if one() == 1 {{ Some({mk['Shelf']()}) }} else {{ None }}"])
    mk["(Shelf, String)"]=lambda:f"({mk['Shelf']()}, {mk['String']()})"
    tests=[]
    for t in range(4):
        b=""
        for _ in range(r.randrange(2,5)):
            if r.random()<.2: b+=r.choice(['own','own_lent_on']).join(['        ',r.choice(['(free_shelf)\n',f'(|y| {{\n{give(2,"Shelf","y",3)}        }})\n'])])
            ty=r.choice(list(mk)); v=name("v"); kind=r.choice(["let","var"])
            b+=f"        {kind} {v}: {ty} = {mk[ty]()}\n"
            d=r.random()
            if d<.12:
                b=b[:b.rindex("        "+kind)]+(give(0,ty,mk[ty](),2) if r.random()<.5 else f"        lend({mk[ty]()}, |y| {{\n{give(2,ty,'y',3)}        }})\n")
            elif d<.3: b+=f"        {'expect '+e_len(ty,v)+' < 1000'}\n"
            elif d<.5 and kind=="var":
                b+=give(r.randrange(1,5),ty,v,2); b+=f"        {v} = {mk[ty]()}\n"+(give(2,ty,v,2) if r.random()<.5 else "")
            else: b+=give(r.randrange(1,5),ty,v,2)
        tests.append(f'test "t{t}" {{\n    provide Alloc = Heap {{}}\n    for turn in 0..3usize {{\n{b}    }}\n}}\n')
    return HEAD+"fn one() -> i32 { 1 }\n"+"\n".join(helpers)+"\n"+"\n".join(tests)
def judged(seed):
    text = gen(random.Random(seed))
    file = KEEP / f"{seed}.dream"
    file.write_text(text)
    how = ["-O"] if seed % 3 == 0 else []
    ran = subprocess.run([DREAM, "test", *how, str(file)], capture_output=True, text=True, timeout=300)
    said = ran.stdout + ran.stderr
    if "error" in said:
        return "refused", seed, next(l for l in said.split("\n") if "error" in l)
    if "panic" in said or "signal" in said or not said.strip().endswith("failed"):
        return "damaged", seed, next((l for l in said.split("\n") if "panic" in l), said[-200:])
    file.unlink()
    return ("some stay" if "never given back" in said else "all given back"), seed, ""

def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    KEEP.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", 4))) as pool:
        found = list(pool.map(judged, range(seed, seed + count)))
    print(dict(collections.Counter(kind for kind, _, _ in found)))
    wrong = [x for x in found if x[0] in ("refused", "damaged")]
    for x in wrong[:20]:
        print(*x)
    sys.exit(bool(wrong))

main()
