import collections
import concurrent.futures
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

os.environ.setdefault("DREAM_VERIFY", "1")
os.environ.pop("DREAM_DIAGNOSTICS", None)

ROOT = pathlib.Path(os.environ.get("ROOT") or pathlib.Path(__file__).resolve().parents[2])
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-std-calls-"))
PLACE = KEEP / "empty"
JOBS = int(os.environ.get("JOBS") or 4)
INTS = {"u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"}
SERVICES = {
    "Alloc": ("", ""), "Out": ("", ""), "Err": ("std.io.OsErr", "OsErr {}"), "Io": ("std.task.TaskIo", "TaskIo.new()"), "Fs": ("std.os.OsFs", "OsFs {}"), "Clock": ("std.os.OsClock", "OsClock {}"),
    "Env": ("std.os.OsEnv", "OsEnv {}"), "Net": ("std.net.OsNet", "OsNet {}"), "Rand": ("std.rand.Random", "Random.new(7)"), "In": ("std.os.TextIn", 'TextIn { text: "abc\\nand more" }'),
}
MADE = {
    "Socket": ("{ let (a, b) = Net.pair() catch { _ => panic(\"no value\") }; Net.close(move b); a }", ["Net"]),
    "World": ("world", []),
    "MemFs": ("MemFs {}", []),
    "Post": ("Net.bind(Address { ip: Ip.LOCAL, port: 0 }) catch { _ => panic(\"no value\") }", ["Net"]),
    "Listener": ("Net.listen(Address { ip: Ip.LOCAL, port: 0 }) catch { _ => panic(\"no value\") }", ["Net"]),
}
RECEIVERS = {"std.bytes": "[u8]", "std.str": "str", "std.slice": "[T]", "std.float": "f64", "std.num": "u32", "std.char": "char", "std.option": "Option<T>", "std.array": "[T; 2]", "std.utf16": "[u16]"}
OF_A_TRAIT = {"Int": "u32", "Float": "f64", "Ord": "str", "Eq": "str", "Hash": "str", "Display": "str", "Debug": "str", "Clone": "str", "Pattern": "str", "Json": "str", "Pack": "u32", "Plain": "u32", "Num": "u32", "Number": "u32", "Read": "str"}
DARK = ("std.macros", "std.derive", "std.shader", "std.simd", "std.intrinsics", "std.memory", "std.foreign")
ENDS_OTHERS = ("std.process", "std.sys", "std.windows", "std.linux", "std.darwin", "std.freebsd", "std.signal", "std.users")
SHOWS = {"Copy", "Clone", "Eq", "Ord", "Hash", "Debug", "Display", "Default", "PartialEq", "PartialOrd", "Show"}
DEEP = 4


def asked(*names):
    done = subprocess.run([DREAM, "api", *names], capture_output=True, text=True, stdin=subprocess.DEVNULL)
    return done.stdout


def split(text, at=","):
    parts, depth, begin = [], 0, 0
    for i, c in enumerate(text):
        if c in "([{<":
            depth += 1
        elif c in ")]}" or c == ">" and text[i - 1:i] != "-":
            depth -= 1
        elif c == at and depth == 0:
            parts.append(text[begin:i].strip())
            begin = i + 1
    rest = text[begin:].strip()
    return parts + [rest] if rest else parts


def closing(text, i):
    depth = 0
    for k in range(i, len(text)):
        if text[k] in "([{<":
            depth += 1
        elif text[k] in ")]}" or text[k] == ">" and text[k - 1] != "-":
            depth -= 1
            if depth == 0:
                return k
    return len(text)


class Fn:
    def __init__(self, module, owner, text, of=""):
        self.module, self.owner, self.text, self.of = module, owner, text, of
        m = re.match(r"(?:\w+ )*?fn (\w+)", text)
        self.name = m[1]
        i, self.generics = m.end(), {}
        if text[i:i + 1] == "<":
            k = closing(text, i)
            for g in split(text[i + 1:k]):
                name, _, bound = g.partition(":")
                self.generics[name.removeprefix("const ").strip()] = bound.strip()
            i = k + 1
        k = closing(text, i)
        self.params = []
        for q in split(text[i + 1:k]):
            mode = "read"
            for word in ("mut", "move"):
                if q.startswith(word + " "):
                    mode, q = word, q[len(word) + 1:]
            name, _, ty = q.partition(":")
            ty = re.sub(r" from (\([^)]*\)|[\w.]+)$", "", ty.strip())
            self.params.append((mode, name.split()[0], re.sub(r" = .*$", "", ty)))
        rest = text[k + 1:]
        self.gives, self.fails, self.says = "", "fails" in rest, ""
        g = re.match(r"\s*->\s*", rest)
        if g:
            rest = rest[g.end():]
            depth, end = 0, len(rest)
            for m in re.finditer(r"[(\[{<]|[)\]}]|(?<!-)>| (?:from|needs|fails|requires|ensures|with)\b", rest):
                if m[0].startswith(" "):
                    if depth == 0:
                        end = m.start()
                        break
                else:
                    depth += 1 if m[0] in "([{<" else -1
            self.gives, rest = rest[:end].strip(), rest[end:]
        said = re.search(r" from (\([^)]*\)|[\w.]+)", rest)
        self.says = said[1] if said else ""
        needs = re.search(r"\bneeds (.*?)(?= requires| ensures| fails| from|$)", rest)
        self.needs = [n.removeprefix("shared ").strip() for n in split(needs[1])] if needs else []


class Std:
    def __init__(self):
        modules = sorted(set(re.findall(r"^\s*(?:module )?(std(?:\.\w+)*)", asked(), re.M)))
        self.fns, self.types, self.placed, self.counts = [], {}, {}, set()
        with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
            for module, text in zip(modules, pool.map(asked, modules)):
                of = ""
                for line in text.splitlines():
                    if line.startswith("  methods of "):
                        of = line.removeprefix("  methods of ").rstrip(":")
                    t = re.match(r"\s+(?:linear |exclusive |sealed )*(struct|enum|trait|service) (\w+)(<[^{]*?>)?", line)
                    if t:
                        self.types[t[2]] = self.placed[module, t[2]] = (module, t[1], [g.partition(":")[0].removeprefix("const ").strip() for g in split((t[3] or "<>")[1:-1])], line.strip())
                        self.counts |= {(t[2], g.partition(":")[0].removeprefix("const ").strip()) for g in split((t[3] or "<>")[1:-1]) if g.endswith(": usize")}
                    elif re.match(r"\s+(?:\w+ )*fn ", line):
                        self.fns.append(Fn(module, "", line.strip(), of))
            names = sorted(self.types)
            self.shown = set()
            for name, text in zip(names, pool.map(lambda n: asked(f"{self.types[n][0]}.{n}"), names)):
                if re.search(r"^\s+implements .*\bDebug\b", text, re.M):
                    self.shown.add(name)
                for line in text.splitlines():
                    if re.match(r"\s+(?:\w+ )*fn ", line):
                        self.fns.append(Fn(self.types[name][0], name, line.strip()))
        self.makers, self.givers, self.lookers = (collections.defaultdict(list) for _ in range(3))
        for f in self.fns:
            made = re.match(r"\w+", f.gives)
            if f.owner and made and f.owner not in self.shown and [q[:2] for q in f.params] == [("read", "self")] and set(f.needs) <= {"Alloc"} and not f.generics and not f.fails and "requires" not in f.text:
                self.lookers[f.owner].append(f)
            if f.owner and made and (f.gives == "Self" or made[0] == f.owner) and not any(q[1] == "self" for q in f.params):
                self.makers[f.owner].append(f)
            elif made and made[0] in self.types and f.owner and made[0] != f.owner and f.params and f.params[0][:2] == ("read", "self") and self.types[f.owner][1] == "struct" and not self.types[f.owner][2]:
                self.givers[made[0]].append(f)


class Cannot(Exception):
    pass


class Writer:
    def __init__(self, std, how, module=""):
        self.module = module
        self.std, self.how, self.uses, self.n, self.services, self.has_world = std, how, set(), 0, set(), False

    def fresh(self):
        self.n += 1
        return f"v{self.n}"

    def bound(self, bound):
        if bound.startswith(("fn(", "once fn(", "move fn(")):
            return bound
        words = set(re.findall(r"\w+", bound))
        if bound == "usize":
            return "2"
        if words <= SHOWS:
            return self.how
        if words & {"Int", "Num", "Unsigned", "Number", "Integer", "Word"}:
            return "u32"
        if words & {"Float", "Real"}:
            return "f64"
        for x in words:
            if x in OF_A_TRAIT:
                return OF_A_TRAIT[x]
        raise Cannot(f"bound {bound}")

    def value(self, ty, lines, deep=0, known=None):
        ty = ty.strip()
        if known:
            for g, t in known.items():
                ty = re.sub(rf"(?<![\w.]){g}(?![\w])", lambda _: t, ty)
        if deep > DEEP:
            raise Cannot("too deep")
        ty = re.sub(r"^(view|any|shared) ", "", ty)
        if ty in INTS:
            return "1"
        if ty in ("f32", "f64"):
            return "1.5"
        if ty == "bool":
            return "true"
        if ty == "char":
            return "'a'"
        if ty == "()":
            return "()"
        if ty in ("str", "String"):
            v = self.fresh()
            lines.append(f'let {v} = "abc and more {{n}}".to_string()')
            return f"{v}[..]" if ty == "str" else f"move {v}"
        if ty.startswith("Option<") and closing(ty, 6) == len(ty) - 1:
            return f"Some({self.value(ty[7:-1], lines, deep + 1)})"
        if ty.endswith("?"):
            return f"Some({self.value(ty[:-1], lines, deep + 1)})"
        if ty.startswith("["):
            inner, count = (split(ty[1:-1], ";") + [""])[:2]
            v = self.fresh()
            if count:
                lines.append(f"let {v}: {ty} = [{self.value(inner, lines, deep + 1).removeprefix('move ')}; {count}]")
                return v
            if inner == "u8":
                lines.append(f"let {v}: Vec<u8> = [97, 98, 99, 32]")
                return f"{v}[..]"
            lines.append(f"let {v}: Vec<{inner}> = [{self.value(inner, lines, deep + 1)}, {self.value(inner, lines, deep + 1)}]")
            return f"{v}[..]"
        if ty.startswith("("):
            return "(" + ", ".join(self.value(t, lines, deep + 1) for t in split(ty[1:-1])) + ")"
        g = re.match(r"(?:once |move )?fn\(", ty)
        if g:
            k = closing(ty, g.end() - 1)
            params, rest = split(ty[g.end():k]), ty[k + 1:]
            names = [self.fresh() for _ in params]
            gives = re.match(r"\s*->\s*(.*?)(?= from | fails | needs |$)", rest)
            heads = ", ".join(("mut " if re.match(r"(\w+: )?mut ", q) else "") + x for q, x in zip(params, names))
            if not gives or gives[1] == "()":
                return f"|{heads}| {{}}"
            types = [re.sub(r"^\w+: ", "", q) for q in params]
            if gives[1] in types:
                return f"|{heads}| {names[types.index(gives[1])]}"
            return f"|{heads}| {self.value(gives[1], lines, deep + 1)}"
        g = re.match(r"(?:std\.)?(?:\w+\.)*(\w+)(<.*>)?$", ty)
        if not g:
            raise Cannot(f"type {ty}")
        name, args = g[1], split((g[2] or "<>")[1:-1])
        if name == "Vec":
            v = self.fresh()
            lines.append(f"let {v}: {ty} = [{self.value(args[0], lines, deep + 1)}, {self.value(args[0], lines, deep + 1)}]")
            return f"move {v}"
        if name == "Iter":
            v = self.fresh()
            lines.append(f"let {v}: Vec<{args[0]}> = [{self.value(args[0], lines, deep + 1)}, {self.value(args[0], lines, deep + 1)}]")
            return f"{v}.iter().map(|k| k)"
        if name == "Result":
            return f"Ok({self.value(args[0], lines, deep + 1)})"
        if name not in self.std.types:
            raise Cannot(f"type {name}")
        if self.std.types[name][1] == "trait" and name in OF_A_TRAIT:
            return self.value(OF_A_TRAIT[name], lines, deep + 1)
        if name == "Task":
            self.services.add("Io")
            return f"Io.spawn(|| {self.value(args[0], lines, deep + 1)})"
        if name in MADE:
            if name in ("MemFs",):
                self.uses.add(f"{self.std.types[name][0]}.{name}")
            if "Address" in MADE[name][0]:
                self.uses |= {"std.address.Address", "std.address.Ip"}
            self.services |= set(MADE[name][1])
            self.has_world |= name == "World"
            return MADE[name][0]
        module, kind, generics, line = self.std.placed.get((self.module, name)) or self.std.types[name]
        self.uses.add(f"{module}.{name}")
        if kind == "enum":
            for ways in split(line[line.index("{") + 1:line.rindex("}")]):
                way = re.match(r"(\w+)(\(.*\))?$", ways)
                if way:
                    held = [self.value(t, lines, deep + 1, dict(zip(generics, args))) for t in split(way[2][1:-1])] if way[2] else []
                    return f"{name}.{way[1]}" + (f"({', '.join(held)})" if held else "")
            raise Cannot(f"enum {name}")
        if kind != "struct":
            raise Cannot(f"{kind} {name}")
        known = dict(zip(generics, args))
        why = Cannot(f"nothing makes {name}")
        for maker in sorted(self.std.makers[name], key=lambda f: (f.fails, len(f.params), f.name != "new")):
            before = len(lines)
            try:
                own = known | {q: self.bound(b) for q, b in maker.generics.items()}
                given = [("mut " if mode == "mut" else "") + self.value(t, lines, deep + 1, own) for mode, _, t in maker.params]
                self.need(maker)
                v = self.fresh()
                call = f"{name}.{maker.name}({', '.join(given)})"
                if maker.fails:
                    call += ' catch { _ => panic("no value") }'
                typed = f": {ty}" if args else ""
                lines.append(f"var {v}{typed} = {call}")
                return f"move {v}"
            except Cannot as e:
                del lines[before:]
                why = e
        for giver in sorted(self.std.givers[name], key=lambda f: (f.fails, len(f.params))) if deep < DEEP - 1 else []:
            before = len(lines)
            try:
                of = self.value(giver.owner, lines, deep + 1)
                own = {q: self.bound(b) for q, b in giver.generics.items()}
                given = [("mut " if mode == "mut" else "") + self.value(t, lines, deep + 1, own) for mode, _, t in giver.params[1:]]
                self.need(giver)
                v, w = self.fresh(), self.fresh()
                fails = ' catch { _ => panic("no value") }' if giver.fails else ""
                lines.append(f"let {w} = {of}")
                lines.append(f"var {v} = {w}.{giver.name}({', '.join(given)}){fails}")
                return f"move {v}"
            except Cannot as e:
                del lines[before:]
                why = e
        if "{ .. }" not in line and "{" in line and ".." not in line.split("{")[1]:
            fields = [f.partition(":") for f in split(line[line.index("{") + 1:line.rindex("}")])]
            return f"{name} {{ " + ", ".join(f"{a.strip()}: {self.value(t.strip(), lines, deep + 1, known)}" for a, _, t in fields) + " }"
        if re.search(r"\{\s*\}|\{ \.\. \}", line):
            return f"{name} {{}}"
        raise why

    def need(self, f):
        for n in f.needs:
            name = re.match(r"\w+", n)[0]
            if name not in SERVICES:
                raise Cannot(f"service {name}")
            self.services.add(name)


def shows(value, how):
    if how == "debug":
        return f'Out.println("{{{value}:?}}")'
    if how == "display":
        return f'Out.println("{{{value}}}")'
    if how == "each":
        return f'for each in {value} {{ Out.println("{{each:?}}") }}'
    if how == "failed":
        return f'match {value} {{ Ok(x) => Out.println("{{x:?}}"), Err(_) => {{}} }}'
    return f"_ = {how.format(value)}"


def looked_at(std, name, v, short):
    if name not in std.types or name in std.shown:
        return [shows(v, "debug")]
    return [f"_ = {v}.{g.name}()" for g in std.lookers[name][:6]]


def program(std, f, short, open_as, how, fails=True, says=False):
    w = Writer(std, open_as, f.module)
    inner, outer, given, names = [], [], [], []
    known = {}
    if f.owner:
        module, kind, generics, _ = std.types[f.owner]
        w.uses.add(f"{module}.{f.owner}")
        known |= {g: "2" if (f.owner, g) in std.counts else open_as for g in generics}
        if kind == "trait":
            known["Self"] = OF_A_TRAIT.get(f.owner, open_as)
        if kind == "service":
            if f.owner not in SERVICES:
                raise Cannot(f"service {f.owner}")
            w.services.add(f.owner)
    known |= {g: w.bound(b) for g, b in f.generics.items()}
    receiver = ""
    for i, (mode, name, ty) in enumerate(f.params):
        lines = inner if i == short else outer
        if name == "self":
            if not f.owner:
                ty = (RECEIVERS.get(f.module) if f.of in ("", "[T]") else f.of) or ""
                known["T"] = known.get("T", open_as)
            elif f.owner == "Iter":
                ty = f"Iter<{open_as}>"
            elif "Self" in known:
                ty = known["Self"]
            else:
                ty = f.owner + ("<" + ", ".join(known[g] for g in std.types[f.owner][2]) + ">" if std.types[f.owner][2] else "")
        text = w.value(ty, lines, 0, known)
        if text == "world":
            v = text
        else:
            v = w.fresh()
            typed = ""
            if name == "self" and f.owner in ("Option", "Result"):
                typed = f": {ty}"
            lines.append(f"var {v}{typed} = {text}")
        names.append((i, v, mode))
        if name == "self":
            receiver = f"({mode} {v})" if mode == "move" else v
        else:
            given.append(f"{mode} {v}" if mode != "read" else v)
    w.need(f)
    told = f"<{', '.join(known[g] for g in f.generics)}>" if says and f.generics else ""
    if receiver and not f.owner:
        call = f"{receiver}.{f.name}{told}({', '.join(given)})"
    elif not f.owner and re.fullmatch(r"\w+", f.of):
        call = f"{f.of}.{f.name}{told}({', '.join(given)})"
    elif not f.owner:
        w.uses.add(f"{f.module}.{f.name}")
        call = f"{f.name}{told}({', '.join(given)})"
    elif receiver:
        call = f"{receiver}.{f.name}{told}({', '.join(given)})"
    elif "Self" in known:
        call = f"{known['Self']}.{f.name}{told}({', '.join(given)})"
    else:
        of = f"<{', '.join(known[g] for g in std.types[f.owner][2])}>" if std.types[f.owner][2] and std.types[f.owner][1] != "service" else ""
        call = f"{f.owner}{of}.{f.name}{told}({', '.join(given)})"
    if f.fails and fails:
        call += ' catch { _ => panic("failed") }'
    if "Net" in w.services:
        w.services.add("Io")
    provides = [f"provide {s} = {SERVICES[s][1]}" for s in sorted(w.services) if SERVICES[s][0]]
    w.uses |= {SERVICES[s][0] for s in w.services if SERVICES[s][0]}
    own = "provide Alloc = Heap {}; " if short == len(f.params) else ""
    result = "result" if f.gives and f.gives != "()" else "_"
    block = "; ".join([*inner, call])
    call_line = f"var {result} = {{ {own}{block} }}" if result == "result" else f"{{ {own}{block} }}"
    after = [shows("result", how)] if result == "result" else []
    stays = [line for i, v, mode in names if i != short and mode == "mut" for line in looked_at(std, f.owner if f.params[i][1] == "self" else re.match(r"\w*", f.params[i][2])[0], v, short)]
    if result == "_":
        after = stays
    if not stays and result == "_" and receiver and short != 0:
        again, more = [], []
        for mode, name, ty in f.params:
            if name != "self":
                text = w.value(ty, again, 0, known)
                v = w.fresh()
                again.append(f"var {v} = {text}")
                more.append(f"{mode} {v}" if mode != "read" else v)
        failed = ' catch { _ => panic("failed") }' if f.fails and fails else ""
        after = [*again, f"{receiver}.{f.name}({', '.join(more)}){failed}"]
    junk = 'let z = "zzzzzzzzzzzzzzzz {n}".to_string(); Out.println(z)'
    uses = "".join(f"use {u}\n" for u in sorted(w.uses) if not u.startswith("std.vec.Vec") and u.count("."))
    if w.has_world:
        uses += "use std.sim.{World, each_seed}\n"
    text = uses + f"fn work(n: u32{', world: World' if w.has_world else ''}) needs Out, Alloc {{\n    " + "\n    ".join([*provides, *outer, call_line, *junk.split("; "), *after]) + "\n}\n"
    begin = "each_seed(1, |world| work(3, world))" if w.has_world else "work(3)"
    return text + f"fn main() needs Out {{ provide Alloc = Heap {{}}; {begin} }}\n"


def run(text, name):
    path = KEEP / f"{name}.dream"
    path.write_text(text)
    try:
        got = subprocess.run([DREAM, "run", "--interp", "--no-cache", str(path)], cwd=PLACE, capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_CLOSES": "always"}, timeout=60)
    except subprocess.TimeoutExpired:
        return "slow", ""
    said = (got.stdout + got.stderr).decode(errors="replace")
    codes = re.findall(r"error (E\d+): (.*)", said)
    if codes:
        borrow = all(c[0].startswith("E05") or c[0] in ("E0208",) for c in codes)
        return ("refused" if borrow else "no program"), " ".join(codes[0])
    if got.returncode == 102 or "undefined" in said or "no longer live" in said or "freed" in said:
        return "HOLE", said[-600:]
    if got.returncode:
        return "stops", said[-200:]
    return "right", said[-100:]


def one(job):
    std, i, f = job
    seen = []
    views = lambda t: not re.fullmatch(r"\(?[\s,]*((%s|bool|char|f32|f64|\(\))[\s,]*)*\)?" % "|".join(INTS), t)
    for short in range(len(f.params) + 1):
        if short < len(f.params) and f.params[short][2] in INTS | {"bool", "char", "f32", "f64"} or short == len(f.params) and "Alloc" not in f.needs:
            continue
        got, tried = None, []
        for open_as in ("str", "u32", "u8", "f64"):
            generic = f.generics or f.owner and (std.types[f.owner][2] or std.types[f.owner][1] == "trait")
            if open_as != "str" and not generic:
                break
            iter_like = f.gives.startswith(("Iter<", "Drain")) or "Iter" in f.gives
            for how in (["each", "debug"] if iter_like else ["debug", "each", "display", "{}.len", "{}.clone()", "keep"]):
                try:
                    text = program(std, f, short, open_as, how if how != "keep" else "{}")
                except (Cannot, IndexError, KeyError) as e:
                    tried.append(("cannot", str(e), ""))
                    break
                got = (*run(text, f"{i}-{short}"), text)
                if got[1].startswith("E0304"):
                    text = program(std, f, short, open_as, how if how != "keep" else "{}", False)
                    got = (*run(text, f"{i}-{short}"), text)
                if got[1].startswith("E0201") and f.generics:
                    text = program(std, f, short, open_as, how if how != "keep" else "{}", True, True)
                    got = (*run(text, f"{i}-{short}"), text)
                tried.append(got)
                if got[0] not in ("no program",):
                    break
                if not f.gives:
                    break
            if tried[-1][0] not in ("no program", "cannot"):
                break
        seen.append((short, *(tried[-1] if tried[-1][0] not in ("no program", "cannot") else tried[0])))
    return i, f, seen


def main():
    PLACE.mkdir(parents=True, exist_ok=True)
    std = Std()
    is_dark = lambda f: f.module.startswith(DARK + ENDS_OTHERS) or f.text.startswith(("comptime", "ghost", "macro")) or "ptr<" in f.text or "foreign fn" in f.text or "Self.Foreign" in f.text
    fns = [f for f in std.fns if not is_dark(f) and (os.environ.get("ABOUT") or "") in f"{f.module}.{f.owner}.{f.name}"]
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    KEEP.mkdir(parents=True, exist_ok=True)
    counts, holes, why, functions = collections.Counter(), [], collections.Counter(), collections.Counter()
    out = []
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for i, f, seen in pool.map(one, [(std, i, f) for i, f in enumerate(fns) if i % of == part]):
            kinds = {s[1] for s in seen}
            functions["nothing to end" if not seen else "called" if kinds & {"right", "refused", "stops", "HOLE"} else "closed to safe code" if any("raw memory" in s[2] for s in seen) else "not called"] += 1
            for short, kind, said, text in seen:
                counts[kind] += 1
                out.append((f.module, f.owner, f.text, short, kind, said, text))
                if kind == "HOLE":
                    holes.append((f, short, said, text))
                if kind in ("no program", "cannot"):
                    why[re.sub(r"`[^`]*`", "..", said)[:80]] += 1
    json.dump(out, open(KEEP / "seen.json", "w"))
    print(len(fns), "functions", dict(functions), dict(counts))
    for x, n in why.most_common(int(os.environ.get("SHOW") or 12)):
        print("   ", n, x)
    for f, short, said, text in holes[:12]:
        print("HOLE", f.module, f.owner, f.text, "short:", short, "\n", text, said)
    sys.exit(bool(holes))


if __name__ == "__main__":
    main()
