import sys,os,shutil,re
src,to=sys.argv[1:3]
os.makedirs(to,exist_ok=True)
for f in os.listdir(to):
    if f[0]!='.': os.remove(os.path.join(to,f))
for f in os.listdir(src):
    if f.endswith(".dream") and f[0]!=".": shutil.copy(os.path.join(src,f),to)
s=open(src+"/random.dream").read()
def r(a,b,n=1):
    global s
    assert s.count(a)>=1,a
    s=s.replace(a,b) if n==0 else s.replace(a,b,n)
s=re.sub(r"needs Alloc\n","needs Out, Alloc\n",s)
s=s.replace("fn change(mut page: Page<Print>, mut p: Plain, mut d: Dice)\n","fn change(mut page: Page<Print>, mut p: Plain, mut d: Dice)\n    needs Out\n")
s=s.replace("fn write(mut page: Page<Print>, mut p: Plain, mut d: Dice)\n","fn write(mut page: Page<Print>, mut p: Plain, mut d: Dice)\n    needs Out\n")
r("    p.put(s, up, style, TEXTS)\n",'    Out.print("add {s} {up} {left}")\n    say(style)\n    p.put(s, up, style, TEXTS)\n')
r("    page.shift(s, left)\n",'    page.shift(s, left)\n    Out.println("shift {s} {left}")\n')
r("    note(mut p, all, up, page)\n",'    note(mut p, all, up, page)\n    Out.println("bring {s} {up} {left}")\n    for m in all { Out.println("goes {m.was} {m.now}") }\n    Out.println("gone")\n')
r("    page.remove(gone)\n",'    page.remove(gone)\n    Out.println("remove {gone}")\n')
r("    page.style(s, style)\n",'    page.style(s, style)\n    Out.print("style {s}")\n    say(style)\n')
r("    page.write(s, text)\n",'    page.write(s, text)\n    Out.println("write {s} {text}")\n')
r("    let l = from_scratch(p, page.font)\n",'    let l = from_scratch(p, page.font)\n    Out.println("look")\n')
r("        assert w as i64 == l.w[s]",'        if s == 0 { Out.println("box 0 {w} {h} 0 0") } else { let (x, y) = page.layout.position(s); Out.println("box {s} {w} {h} {x} {y}") }\n        assert w as i64 == l.w[s]')
r("    var page = Page.new(move print, first)\n",'''    Out.print("new")
    say(first)
    Out.println("font {print.space} {print.line}")
    for w in print.words { Out.print("text"); for x in w { Out.print(" {x}") }; Out.println("") }
    var page = Page.new(move print, first)
''')
s+='''
fn number(p: Place) -> i32 {
    match p {
        Start => 0
        Center => 1
        End => 2
    }
}

fn say(s: Style)
    needs Out
{
    let way = if s.kids == Row { 1 } else { 0 }
    Out.println(" {s.width.least} {s.width.most} {s.width.pull} {s.height.least} {s.height.most} {s.height.pull} {s.padding} {s.gap} {way} {s.margin} {number(s.along)} {number(s.across)}")
}
'''
open(to+"/random.dream","w").write(s)
m=open(src+"/main.dream").read()
i=m.index("fn main()"); j=m.index("\ntest ")
m=m[:i]+"fn main()\n    needs Out, Alloc\n{\n    play()\n}\n"+m[j:]
open(to+"/main.dream","w").write(m)
