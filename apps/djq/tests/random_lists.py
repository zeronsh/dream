import json
import random

r = random.Random()

WORDS = ["ab", "cd", "", "é", "ab\n", "x\"y", "a b", "10", "1"]
NUMBERS = ["0", "1", "2", "3", "-1", "2.5", "1e3", "-0", "100000000000000000001", "1.50", "1e400", "7", "4", "0.1"]


def number():
    return r.choice(NUMBERS)


def word():
    return json.dumps(r.choice(WORDS), ensure_ascii=r.random() < 0.5)


def record():
    if r.random() < 0.06:
        return r.choice(["null", "1", "\"s\"", "[]", "[1,2]", "true", "{}", "nan", "[[3]]"])
    parts = []
    if r.random() < 0.95:
        parts.append('"a":' + (number() if r.random() < 0.93 else r.choice(["null", "\"s\"", "[1]", "{}", "false"])))
    if r.random() < 0.95:
        parts.append('"b":' + (word() if r.random() < 0.93 else r.choice(["null", "3", "[2]"])))
    if r.random() < 0.7:
        parts.append('"ok":' + r.choice(["true", "false", "null"]))
    if r.random() < 0.7:
        parts.append('"t":[' + ",".join(r.choice([word, number])() for _ in range(r.randrange(4))) + "]")
    if r.random() < 0.5:
        parts.append('"u":{"a":' + number() + ',"n":' + word() + "}")
    if r.random() < 0.05:
        parts.append('"a":' + number())
    if r.random() < 0.2:
        r.shuffle(parts)
    space = r.choice(["", "", " ", "\n"])
    return "{" + ("," + space).join(parts) + "}"


def number_of():
    return r.choice([".a", ".a", ".u.a", ".a", "(.t|length)", ".a?", "(.a//0)", "(.b|length)", ".a+1", "(.a|floor)"])


def key():
    return r.choice([".a", ".b", ".ok", ".u.a", ".u.n", ".a,.b", "[.a,.ok]", ".t[0]", ".a>1", ".", ".u", "length", "type", "-(.a)", ".a?", "empty", ".t[]", "(.a|tostring)", "1", ".b//.a", "error", "$x"])


def test():
    return r.choice([".ok", ".a>1", ".a==.u.a", '.b=="ab"', "(.a>0 and .ok)", "(.t|length)>1", 'type=="object"', ".a", ".ok,.a", "true", "false", "(.t|index(1))", "empty", "error(.a)", "$x", "(.b|test(\"a\"))"])


def each(d):
    k = r.randrange(24)
    if k < 5:
        return number_of()
    if k < 8:
        return key()
    if k == 8:
        return "{a,b}"
    if k == 9:
        return "{b,n:" + number_of() + "}"
    if k == 10:
        return "select(" + test() + ")"
    if k == 11:
        return "select(" + test() + ")|" + each(d)
    if k == 12:
        return ".t[]" + r.choice(["", "?"])
    if k == 13:
        return ".t|" + (whole(d - 1) if d > 0 else "length")
    if k == 14:
        return "(" + each(d) + "),(" + each(d) + ")"
    if k == 15:
        return "[" + each(d) + "]"
    if k == 16:
        return ".a=" + number()
    if k == 17:
        return "del(.a)"
    if k == 18:
        return "try " + r.choice(["error(.b)", "(.a+.b)", ".t.x"]) + r.choice(["", " catch .", " catch 1"])
    if k == 19:
        return "if " + test() + " then " + each(d) + " else " + each(d) + " end"
    if k == 20:
        return ". as $r|" + r.choice(["$r.a", "[$r.a,$r.b]", "$r", "range(2)|[.,$r.b]"])
    if k == 21:
        return r.choice(["error", "error(.b)", "(.a|error)", ".a.x", "debug", "input_line_number", "input", "tojson", "to_entries", "keys", "limit(1;.t[])", "first(.t[])", "$__loc__", "not", ". as [$p]|$p", "$x[0]"])
    if k == 22:
        return "reduce .t[] as $e (0;.+1)"
    return "."


def step(d):
    k = r.randrange(26)
    if k < 6:
        return "map(" + each(d) + ")"
    if k < 9:
        return "map(select(" + test() + "))"
    if k < 12:
        return "group_by(" + key() + ")"
    if k < 14 and d > 0:
        return "group_by(" + key() + ")|map(" + whole(d - 1) + ")"
    if k == 14:
        return "unique_by(" + key() + ")"
    if k == 15:
        return "sort_by(" + key() + ")"
    if k == 16:
        return r.choice(["unique", "sort", "reverse", "flatten", "to_entries", "tojson|fromjson", "transpose", "map_values(.a?)", "map(.t?)", "flatten(1)"])
    if k == 17:
        return "[.[]|" + each(d) + "]"
    if k == 18:
        return "[.[]" + r.choice(["", "?", ".t[]?", ".a"]) + "]"
    if k == 19:
        return "[limit(" + r.choice(["0", "1", "2", "5", "-1"]) + ";.[]" + r.choice(["", "|" + each(d)]) + ")]"
    if k == 20:
        return r.choice([".[1:]", ".[:2]", ".[-2:]", ".[1:3]"])
    if k == 21:
        return "[foreach .[] as $e (0;.+1;" + r.choice([".", "[.,$e]", "$e", "select(.>1)|$e"]) + ")]"
    if k == 22:
        return "(" + step(d) + ")?" if r.random() < 0.5 else "try (" + step(d) + ") catch [.]"
    if k == 23:
        return ". as $all|" + step(d)
    if k == 24:
        return "to_entries|map(" + r.choice([".key", ".value", ".value.a?"]) + ")"
    return "map(" + key() + ")"


def end(d):
    k = r.randrange(40)
    if k < 3:
        return "length"
    if k < 6:
        return "add"
    if k == 6:
        return "add(.[]" + r.choice(["", ".a", "|" + each(d)]) + ")"
    if k < 9:
        return r.choice(["min", "max"])
    if k < 12:
        return r.choice(["min_by", "max_by"]) + "(" + key() + ")"
    if k < 14:
        return r.choice(["first", "last", ".[0]", ".[-1]", ".[1]", "nth(2)", ".[0].a", ".[-1].b", ".[0]?", "first(.[])", "last(.[])"])
    if k < 16:
        return ".[]" + r.choice(["", "|" + each(d), "?"])
    if k < 18:
        return "{n:length," + "x:(" + end(d) + ")}"
    if k == 18:
        return "(" + end(d) + ")/length"
    if k == 19:
        return "[" + end(d) + "," + end(d) + "]"
    if k == 20:
        return "(" + end(d) + "),(" + end(d) + ")"
    if k == 21:
        return r.choice(["any", "all", "any(" + test() + ")", "all(" + test() + ")", "any(.[];" + test() + ")", "isempty(.[])", "isempty(.[]|" + each(d) + ")"])
    if k == 22:
        return "reduce .[] as $e (" + r.choice(["0", "{}", "null", "[]", "length", "empty"]) + ";" + r.choice([".+$e.a", ".+1", ".[$e.b]+=1", ".+[$e.a]", "$e", "empty", ".,1", "error($e)", "if $e.ok then .+1 else . end"]) + ")"
    if k == 23:
        return "foreach .[] as $e (0;.+1;" + r.choice([".", "[.,$e.a]"]) + ")"
    if k == 24:
        return "length as $n|" + r.choice(["map(.a)|add/$n", "$n", ".[0]|[$n,.]", "group_by(.a)|map(length/$n)"])
    if k == 25:
        return "(" + end(d) + ") as $v|" + r.choice(["$v", "map(select(.a==$v))|length", "[$v,length]", ".[]|select(.==$v)"])
    if k == 26:
        return "try (" + end(d) + ") catch " + r.choice([".", "1", "[.]"])
    if k == 27:
        return "(" + end(d) + ")?"
    if k == 28:
        return "(" + end(d) + ")//(" + end(d) + ")"
    if k == 29:
        return "if " + r.choice(["length>2", "any(.ok?)", "(.[0].a)==1", ".==[]"]) + " then " + end(d) + " else " + end(d) + " end"
    if k == 30:
        return r.choice(["first(.[]|%s)", "[limit(2;.[]|%s)]", "last(.[]|%s)"]) % each(d)
    if k == 31:
        return "label $f|.[]|" + each(d) + "|if .==1 then .,break $f else . end"
    if k == 32:
        return "def f: " + step(d) + ";f|" + end(d)
    if k == 33:
        return "def f(g): map(g);f(" + each(d) + ")|" + end(d)
    if k == 34:
        return r.choice(["index(1)", "contains([1])", "has(0)", "tojson", "keys", "tostring", "type", "not", "input", "[inputs]|length", "join(\",\")", "tojson|length", "implode", "error", "IN(.[];1)", "INDEX(.a)", "@csv", "debug|length", "[paths]|length", "min_by(.a)|.b", "..|numbers", "ltrimstr(1)|length", "$x|add", ".==[]"])
    return "."


def whole(d):
    return "|".join([step(d) for _ in range(r.choice((0, 0, 1, 1, 1, 2, 2, 3)))] + [end(d)])


def broken(text):
    k = r.randrange(5)
    at = r.randrange(len(text) + 1)
    if k == 0:
        return text[:at]
    if k == 1:
        return text[:at] + r.choice(["}", "]", ",", "x", "\"", ":", "{", "\x01"]) + text[at:]
    if k == 2:
        return text[:at] + text[at + 1:]
    if k == 3:
        return text + r.choice(["]", "}", "x", "[", "1", " [1,2]", ",1"])
    return text.replace(",", ",,", 1)


def random_lists(seed, count, wide=False):
    r.seed(seed)
    for _ in range(count):
        items = [record() for _ in range(r.choice((0, 1, 2, 3, 5, 8, 14)))]
        program = whole(r.choice((0, 1, 1, 2)))
        flags = ["-c", "--argjson", "x", "[1]"]
        k = 4 + r.randrange(2) if wide else r.randrange(5)
        if k < 2:
            flags += ["-s"]
            text = r.choice(["\n", " "]).join(items)
        elif k < 4:
            flags += ["-n"]
            text = "\n".join(items)
            source = r.choice(["inputs", "inputs", "inputs", "inputs|.a", "inputs|select(" + test() + ")", "input,inputs", "limit(3;inputs)", "inputs?", "1,inputs"])
            k = r.randrange(8)
            if k < 6:
                program = "[" + source + "]|" + program
            elif k == 6:
                program = "reduce " + source + " as $e (" + r.choice(["0", "{}", "null", "[]"]) + ";" + r.choice([".+$e.a", ".+1", ".[$e.b]+=1", ".+[$e]", "$e", ".+[$e.a]|sort"]) + ")"
            else:
                program = r.choice(["[inputs]|length,length", "[inputs],[inputs]", "[[inputs]|length,.]", "first(inputs),([inputs]|" + program + ")", "[inputs] as $l|$l|" + program, "{a:[inputs|.a],b:1}|.a|add"])
        else:
            text = "[" + (",\n" if r.random() < 0.3 else ",").join(items) + "]"
            if r.random() < 0.2:
                text += r.choice(["\n", " "]) + r.choice([text, "1", "[]", "[[1],[2]]", "null"])
            if r.random() < 0.1:
                program = "., input" if r.random() < 0.5 else "[.,input]|length"
        if r.random() < 0.12:
            text = broken(text)
        if wide:
            place = [i for i, c in enumerate(text) if c in "[,"] or [0]
            at = r.choice(place) + 1 if r.random() < 0.7 else 1
            text = text[:at] + " " * r.choice((66000, 140000)) + text[at:]
        yield flags + [program], text.encode()
