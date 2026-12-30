import itertools
import os
import re
import zlib

import callbacks_that_hold_places as places
import what_tasks_show as base

TYPES = {
    "an array": "[u64; 2]",
    "a part of an array": "[u64; 3]",
    "a word": "[u64; 1]",
    "bytes": "[u8; 3]",
    "two floats": "[f32; 2]",
    "four floats": "[f32; 4]",
    "two doubles": "[f64; 2]",
    "a struct of floats": "Floats",
    "floats in a struct": "Many",
    "4 KB": "[u64; 512]",
    "a field": "Flat",
    "a field by a function": "Flat",
    "a struct": "Flat",
    "a pair": "(u8, [u64; 2])",
    "a word by value": "u64",
}
FN = "@noinline fn in@(PARAM) -> RET needs Io, Alloc { OPEN DO SHUT }"
FROM = {
    "a parameter": ("P: T", "", "", "P"),
    "a mut parameter": ("mut P: T", "", "", "mut P"),
    "a moved parameter": ("move P: T", "", "", "P"),
    "a parameter's option by if": ("q: Option<T>", "if q is Some(P) {", "} else { panic(\"none\") }", "Some(P)"),
    "a parameter's option by match": ("q: Option<T>", "match q { Some(P) => {", "}, None => panic(\"none\") }", "Some(P)"),
    "a parameter's list by for": ("q: [T; 2]", "for P in q {", "}; panic(\"none\")", "[P, P]"),
    "a parameter's pair": ("q: (T, u8)", "let (P, _) = q;", "", "(P, 1u8)"),
    "a parameter's field": ("q: Around<T>", "let P = q.v;", "", "Around { v: P, n: 1 }"),
    "a parameter, looked at": ("q: T", "let P = q;", "", "P"),
    "a parameter of a method": (None, "", "", "P"),
    "a closure's parameter": ("q: T", "let g = |P: T| { ", "}; g(q)", "P"),
    "a lent closure's parameter": ("q: T", "with(q, |P: T| {", "})", "P"),
    "a moved closure's parameter": ("q: T", "with(q, move |P: T| {", "})", "P"),
    "a parameter in a lent closure": ("P: T", "call(|| {", "})", "P"),
    "a parameter in a moved closure": ("P: T", "call(move || {", "})", "P"),
    "a parameter in two closures": ("P: T", "call(|| call(move || {", "}))", "P"),
}
PART_OF_ALL = int(os.environ.get("ONE_OF") or 16)
THEN = ("looked at", "given back", "kept in a list", "kept in an option", "kept outside a lent closure", "taken along by a jump")


def cases():
    only = os.environ.pop("CASES_WITH", "")
    way = lambda c: zlib.crc32(" | ".join(c).encode())
    for case in places.cases():
        if case[1] not in TYPES:
            continue
        for of, then in itertools.product(FROM, THEN):
            whole = (*case[:4], of, then, "TaskIo")
            if way(whole) % PART_OF_ALL == 0 and re.search(only, " | ".join(whole)):
                yield whole


def line(i, case):
    of, then = case[4:6]
    ty, functions = TYPES[case[1]], []

    def placed(at, p, make, before, run, see, whole):
        param, opened, shut, handed = FROM[of]
        inside = lambda t: re.sub(r"\bT\b", lambda _: ty, re.sub(r"\bP\b", p, t))
        out = ""
        if whole is None or then == "looked at":
            ret, do, seen = "bool", f"let r = RUN; let o = over(3); o && {see}", f"s{at}"
        elif then == "kept outside a lent closure":
            ret, do, seen = "bool", f"var kept: Option<{whole}> = None; call(|| {{ kept = Some(RUN) }}); let r = kept else {{ panic(\"none\") }}; let o = over(3); o && {see}", f"s{at}"
        elif then == "taken along by a jump":
            r = re.search(r"r(\d)", see)[0]
            functions.append(f"@noinline fn jump{at}({r}: {whole}, k: u64) -> bool needs Io, Alloc {{ let o = over(k); o && {see} }}")
            ret, do, seen = "bool", f"become jump{at}(RUN, 3)", f"s{at}"
        elif then == "given back":
            ret, do, seen = whole + (" from SELF" if re.search(r"\[u|\[f|view|Shows", whole) else ""), "RUN", see
        elif then == "kept in a list":
            ret, do, seen, out = "()", "out.push(RUN)", see, f", mut out: Vec<{whole}>"
        else:
            ret, do, seen, out = "()", "out = Some(RUN)", see, f", mut out: Option<{whole}>"
        r = re.search(r"r(\d)", see)[0]
        do = (before + "; " if before else "") + do.replace("let r =", f"let {r} =").replace("RUN", run)
        if "for " in opened:
            do = "return " + do if then == "given back" else do if then == "taken along by a jump" else re.sub("o && (.*)$", r"return o && \1", do) if ret == "bool" else do + "; return ()"
        body = f"{inside(opened)} {do} {inside(shut)}"
        if param is None:
            functions.append(f"trait In{at} {{ fn in{at}(self{out}) -> {ret.replace('SELF', 'self')} needs Io, Alloc }} impl In{at} for {ty} {{ @noinline fn in{at}(self{out}) -> {ret.replace('SELF', 'self')} needs Io, Alloc {{ {re.sub(rf'(?<![.]){p}(?![0-9])', 'self', body)} }} }}")
            call = f"{p}.in{at}(OUT)"
        else:
            name = p if param.endswith("P: T") else "q"
            functions.append(f"@noinline fn in{at}({inside(param)}{out}) -> {ret.replace('SELF', name)} needs Io, Alloc {{ {body} }}")
            call = f"in{at}({inside(handed)}, OUT)"
        make = make.replace("let ", "var ", 1) if of == "a mut parameter" else make
        if out:
            start = f"var out{at}: Vec<{whole}> = []" if "Vec<" in out and then == "kept in a list" else f"var out{at}: Option<{whole}> = None"
            taken = f"let {r} = out{at}.pop() else {{ panic(\"none\") }}" if then == "kept in a list" else f"let {r} = out{at} else {{ panic(\"none\") }}"
            return f"{make}; {start}; {call.replace('OUT', f'mut out{at}')}; {taken}", seen
        call = call.replace(", OUT", "").replace("OUT", "")
        return f"{make}; let {seen if ret == 'bool' else r} = {call}", seen

    text = places.line(i, case[:4] + case[6:], placed)
    text = " ".join(functions) + " " + text
    if zlib.crc32("|".join(case).encode()) // PART_OF_ALL % 3 == 0:
        text = re.sub(r"(?<![\w.])([a-z]\w*(?:\.[a-z]\w*)*)\[\.\.\]", r"all! { \1 }", text)
    return text


HEAD = places.HEAD + "macro all(input: Tokens) -> Code { quote { $input[..] } }\nstruct Around<T> { v: T, n: usize }\n@noinline fn with<T, U>(x: T, f: fn(T) -> U) -> U { f(x) }\n"
base.HEAD, base.cases, base.line, base.body = HEAD, cases, line, lambda case: line(0, case)
base.NO_PROGRAM = "E0500: this closure moves|E0100|E0111"
fine = base.is_fine
base.is_fine = lambda c: c[4] == "a moved parameter" and c[5] == "looked at" and fine((*c[:4], c[6]))
if __name__ == "__main__":
    base.main()
