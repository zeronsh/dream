import json
import random

r = random.Random()


def val(d=0):
    k = r.randrange(12 if d < 3 else 8)
    if k == 0:
        return "null"
    if k == 1:
        return r.choice(["true", "false"])
    if k <= 4:
        return r.choice(["0", "1", "2", "-1", "1.5", "3", "10", "1e3", "-0", "0.1", "100000000000000000001", "1.50", "-2.5", "7", "1E-7", "4e400"])
    if k <= 7:
        return json.dumps(
            r.choice(
                ["", "a", "b", "ab", "abc", "é", "x y", "1", "a,b", "AbC", "\u0000", "aXbX", "2015-03-05T23:51:47Z", "null", "[1]", "😀z", "1.0", '\t"\\']
            ),
            ensure_ascii=r.random() < 0.3,
        )
    if k <= 9:
        return "[" + ",".join(val(d + 1) for _ in range(r.randrange(4))) + "]"
    ks = r.sample(["a", "b", "c", "é", "a b", "0"], r.randrange(4))
    return "{" + ",".join(json.dumps(x) + ":" + val(d + 1) for x in ks) + "}"


zero = '. .. .a .b .c .[0] .[1] .[-1] .[] .[]? .a? .b[] .[1:] .[:1] .["a"] length keys type not add empty null true false any all flatten reverse sort unique min max tostring tonumber tojson fromjson to_entries from_entries values nulls numbers strings arrays objects iterables scalars booleans ascii_downcase ascii_upcase explode implode paths tostream transpose first last floor sqrt error input_line_number utf8bytelength ltrimstr("a") trim abs toarray keys_unsorted $x $y isnan infinite nan halt_error @text @json @html @uri @csv @tsv @sh @base64 @base64d @base32 @base32d @urid env.zz input getpath(["a","b"]) .a.b .a[0] ..? leaf_paths splits("a") combinations todate gmtime mktime significand trunc round ceil exp log2 isvalid(.) isempty(.) error(null) tojson input_filename $__loc__ [.[]?] has("a") has(0) inside("abc") join(",") limit(2;.[]?) getpath([]) skip(1;.[]?) pick(.a) pick(.[0]) debug ascii halt have_decnum del(.a) del(.[0]) del(.[]) del(.[1:]) to_entries with_entries(.value|=1) walk(.) .[2:4] .[-2:] .[1.5] .[null] "\\(.)" @base64"\\(.)-" tojson flatten(1) min_by(.a) max_by(.a) sort_by(.a) group_by(.a) unique_by(.a) finites normals getpath(["a",0])'.split(
    " "
)


def e(d):
    if d <= 0 or r.random() < 0.12:
        return r.choice(zero) if r.random() < 0.75 else val(2)
    k = r.randrange(46)
    a = lambda: e(d - 1)
    if k < 9:
        return f"{a()}|{a()}"
    if k < 11:
        return f"({a()}),{a()}"
    if k < 16:
        return f'({a()}) {r.choice(["+","-","*","/","%","==","!=","<","<=",">",">=","and","or","//"])} ({a()})'
    if k == 16:
        return f"[{a()}]"
    if k == 17:
        return "{a:" + f"({a()}),b:({a()})" + "}"
    if k == 18:
        return "{(" + a() + '|tostring):1,"x\\(' + a() + ')":2}'
    if k == 19:
        return f"if {a()} then {a()} else {a()} end"
    if k == 20:
        return f"if {a()} then {a()} end"
    if k == 21:
        return f'try ({a()}) catch {r.choice([".","(.|tostring)","1"])}'
    if k == 22:
        return f"({a()})?"
    if k == 23:
        return f"reduce ({a()}) as $x ({a()};{a()})"
    if k == 24:
        return f"foreach ({a()}) as $x ({a()};{a()})"
    if k == 25:
        return f"foreach ({a()}) as $x ({a()};{a()};{a()})"
    if k == 26:
        return f"({a()}) as $x|{a()}"
    if k == 27:
        return f"({a()}) as [$x,$y]|{a()}"
    if k == 28:
        return "(" + a() + ") as {a:$x,b:[$y]}|" + a()
    if k == 29:
        return "(" + a() + ") as [$x] ?// {a:$x} ?// $x|" + a()
    if k == 30:
        return f"label $f|{a()}|if . then .,break $f else . end"
    if k == 31:
        return f"def f(g): {a()}|g; f({a()})"
    if k == 32:
        return f"def f($x;g): g|{a()}; f({a()};{a()})"
    if k == 33:
        return f"path({a()})"
    if k == 34:
        return f"({pth(d-1)}) |= ({a()})"
    if k == 35:
        return f'({pth(d-1)}) {r.choice(["=","+=","-=","*=","/=","//=","%="])} ({a()})'
    if k == 36:
        return f'{r.choice(["map","map_values","select","recurse","any","all","first","last","isempty","add","sort_by","group_by","unique_by","min_by","max_by","with_entries","walk","path","paths","del","to_entries|map","limit(3;.)|first","error","has","contains","inside","index","rindex","indices","startswith","endswith","ltrimstr","rtrimstr","trimstr","split","join","flatten","tojson|test","getpath","delpaths","pick","bsearch","todate|test","range","halt_error","splits","ascii","IN","INDEX","combinations","debug","ltrimstr","tojson|scan"])}({a()})'
    if k == 37:
        return f'{r.choice(["limit","skip","nth","until","while","IN","any","all","setpath","range","sub","gsub","test","match","split","JOIN","INDEX","splits","capture","scan","pow","atan2","fmin","ldexp"])}({r.choice(["0","1","2","-1",a()])};{a()})'
    if k == 38:
        return f"[limit(5;{a()})]"
    if k == 39:
        return f". as $x|{a()}"
    if k == 40:
        return f"-({a()})"
    if k == 41:
        return f"({a()})[{a()}]"
    if k == 42:
        return f"({a()})[{a()}:{a()}]"
    if k == 43:
        return f"[paths({a()})]"
    if k == 44:
        return f"def f: {a()}; [f,f]"
    return f"first({a()})"


def pth(d):
    k = r.randrange(9)
    if d <= 0 or k < 3:
        return r.choice(
            [
                ".a",
                ".b",
                ".[0]",
                ".[1]",
                ".[]",
                ".",
                "..",
                ".a.b",
                ".a[]",
                ".[]?",
                ".[1:]",
                ".[:1]",
                ".[-1]",
                ".a?",
                "empty",
                ".c.d",
                "first(.[]?)",
                'getpath(["a","b"])',
                ".[]|.a?",
                "select(.)",
                "recurse",
                "last",
                ".a//.b",
                "if . then .a else .b end",
                '.["a","b"]',
                ".[1,0]",
                "$x",
                "1",
                "null",
                "limit(1;.[]?)",
                "to_entries",
            ]
        )
    if k == 3:
        return f"{pth(d-1)}|{pth(d-1)}"
    if k == 4:
        return f"({pth(d-1)}),({pth(d-1)})"
    if k == 5:
        return f"{pth(d-1)}|select({e(d-1)})"
    if k == 6:
        return f"if {e(d-1)} then {pth(d-1)} else {pth(d-1)} end"
    if k == 7:
        return f"({pth(d-1)})//({pth(d-1)})"
    return f"({e(d-1)}) as $x|{pth(d-1)}"


def random_programs(seed, count):
    r.seed(seed)
    for _ in range(count):
        program = e(r.choice((1, 2, 2, 3, 3, 4)))
        inputs = "\n".join(val() for _ in range(r.choice((1, 1, 2, 3))))
        yield ["-c", "--argjson", "x", '{"a":[1]}', "--arg", "y", "q", program], inputs.encode()
