import collections, concurrent.futures, json, math, os, pathlib, random, shutil, subprocess, sys, tempfile

from on_wasm import RAISED, raise_heap
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM_FOR_WASM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-borders-"))
WAYS = [["--debug"], ["-O"], ["-O", "--small"]]
INTS = {"u8": (8, False), "i8": (8, True), "u16": (16, False), "i16": (16, True), "u32": (32, False), "i32": (32, True), "u64": (64, False), "i64": (64, True), "usize": (32, False), "isize": (32, True)}
LISTS = {"u8": "Uint8Array", "i8": "Int8Array", "u16": "Uint16Array", "i16": "Int16Array", "u32": "Uint32Array", "i32": "Int32Array", "u64": "BigUint64Array", "i64": "BigInt64Array", "usize": "Uint32Array", "isize": "Int32Array", "f32": "Float32Array", "f64": "Float64Array"}
NUMBERS = [*INTS, "f32", "f64"]
SCALARS = [*NUMBERS, "bool"]
HELP = """import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { dirname, join } from "node:path"
import { fileURLToPath } from "node:url"
import { start, Panic, Failure } from "./made.js"
import { held } from "./page.js"

const app = await start({ module: readFileSync(join(dirname(fileURLToPath(import.meta.url)), "made.wasm")), say: () => {} })
held.app = app
const fits = (x, bits, signed) => {
  const all = signed ? BigInt.asIntN(bits, BigInt(x)) : BigInt.asUintN(bits, BigInt(x))
  return bits === 64 ? all : Number(all)
}
const same = (got, wanted, what) => {
  try {
    assert.deepStrictEqual(got, wanted)
  } catch (e) {
    console.log(what, "gave", String(got).slice(0, 80), "for", String(wanted).slice(0, 80))
    process.exitCode = 1
  }
}
"""


def bounds(t):
    bits, signed = INTS[t]
    return (-(1 << bits - 1), (1 << bits - 1) - 1) if signed else (0, (1 << bits) - 1)


def wrapped(x, t):
    bits, signed = INTS[t]
    x &= (1 << bits) - 1
    return x - (1 << bits) if signed and x >> bits - 1 else x


def js(x, t):
    if t == "bool":
        return "true" if x else "false"
    if t in INTS:
        return f"{x}n" if INTS[t][0] == 64 else str(x)
    if t in ("f32", "f64"):
        return "NaN" if math.isnan(x) else "Infinity" if x == math.inf else "-Infinity" if x == -math.inf else "-0" if x == 0 and math.copysign(1, x) < 0 else repr(x)
    if t == "str":
        return json.dumps(x)
    kind = t[1:-1]
    return f"{LISTS[kind]}.of({', '.join(js(v, kind) for v in x)})"


class Made:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.dream, self.page, self.test = [], [], []
        self.imports = []
        self.failures = self.count = 0

    def number(self, t):
        r = self.r
        if t == "bool":
            return r.random() < 0.5
        if t in INTS:
            low, high = bounds(t)
            return min(high, max(low, r.choice([low, low + 1, high, high - 1, 0, 1, r.randint(low, high), high // 2, high // 2 + 1, r.randrange(200)])))
        return r.choice([0.0, -0.0, 1.5, -2.25, math.inf, -math.inf, math.nan, 65536.0, 0.5, float(r.randrange(-(1 << 20), 1 << 20)) / 8])

    def text(self):
        r = self.r
        letters = r.choice(["abc xyz", "abcß", "é😀z", "\ufeffab", "\u0000a\u0001", "a\ud800b", "\udc00", "漢字\n\"\\", "\x7f\x80\u07ff\u0800\uffff"])
        n = r.choice([0, 1, 2, 3, 4, 11, 12, 13, 14, 63, 64, 65, 66, 255, 256, 257, 300, r.randrange(400), r.randrange(100000) if r.random() < 0.1 else 5])
        if r.random() < 0.5 and n:
            k = r.choice([0, n - 1, r.randrange(n)])
            return "a" * k + r.choice(letters) + "a" * (n - 1 - k)
        return "".join(r.choice(letters) for _ in range(n))

    def items(self, t):
        n = self.r.choice([0, 1, 2, 3, 7, 8, 9, 31, 100, self.r.randrange(300)])
        return [self.number(t) for _ in range(n)]

    def value(self, t):
        return self.text() if t == "str" else self.items(t[1:-1]) if t[0] == "[" else self.number(t)

    def mixed(self, names):
        return "0u64" + "".join(f" *% 31 +% {f'{n} as u64' if t != 'bool' else f'({n} as u64)'}" for n, t in names)

    def passes(self, k):
        r = self.r
        params = [(f"p{i}", r.choice([*SCALARS, "str", "[u8]", "[" + r.choice(NUMBERS) + "]"])) for i in range(r.randrange(1, 6))]
        answers = r.choice(SCALARS + ["()"])
        self.imports.append(f"    fn page{k}({', '.join(f'{n}: {t}' for n, t in params)}){'' if answers == '()' else ' -> ' + answers}")
        lists = [n for n, t in params if t[0] == "["]
        self.page.append(f"export function page{k}({', '.join(n for n, _ in params)}) {{\n  held.got = [{', '.join(f'{n}.slice()' if n in lists else n for n, _ in params)}]\n  if (held.nests) held.nests()\n  return held.gives\n}}")
        ret = "" if answers == "()" else f" -> {answers}"
        self.dream.append(f"pub foreign fn f{k}({', '.join(f'{n}: {t}' for n, t in params)}){ret} {{ page{k}({', '.join(n for n, _ in params)}) }}")
        for _ in range(4):
            given = [self.value(t) for _, t in params]
            gives = self.number(answers) if answers != "()" else None
            beyond = answers in INTS and INTS[answers][0] < 64 and r.random() < 0.3
            if beyond:
                gives = r.choice([256, -1, 65536 + 7, -200, 1 << 31, r.randrange(-(1 << 31), 1 << 32)])
            self.test.append(f"held.gives = {'undefined' if gives is None else gives if beyond else js(gives, answers)}")
            answer = js(wrapped(gives, answers), answers) if beyond else "held.gives"
            nests = ""
            if r.random() < 0.4:
                nests = f"held.nests = () => {{ held.nests = null; const kept = held.got; same(app.echo({js(text := self.text(), 'str')} ), {js(text, 'str')}.toWellFormed(), 'nested echo'); held.got = kept }}"
                self.test.append(nests)
            self.test.append(f"same(app.f{k}({', '.join(js(v, t) for v, (_, t) in zip(given, params))}), {answer}, 'f{k} answers')")
            wanted = [js(v, t) + (".toWellFormed()" if t == "str" else "") for v, (_, t) in zip(given, params)]
            self.test.append(f"same(held.got, [{', '.join(wanted)}], 'f{k} is given')")

    def computes(self, k):
        r = self.r
        t = r.choice(list(INTS))
        a, b, c = (r.choice(list(INTS)) for _ in range(3))
        self.dream.append(f"pub foreign fn f{k}(a: {a}, b: {b}, or: bool, c: {c}) -> {t} {{ if or {{ (a as {t} +% b as {t}) *% c as {t} }} else {{ a as {t} -% c as {t} }} }}")
        for _ in range(8):
            x, y, z, o = self.number(a), self.number(b), self.number(c), r.random() < 0.6
            wanted = wrapped((x + y) * z if o else x - z, t)
            self.test.append(f"same(app.f{k}({js(x, a)}, {js(y, b)}, {js(o, 'bool')}, {js(z, c)}), {js(wanted, t)}, 'f{k}')")

    def beyond(self, k):
        r = self.r
        t = r.choice(["u8", "i8", "u16", "i16"])
        bits, signed = INTS[t]
        n = 1 << bits
        self.dream.append(f"@noinline\nfn at{k}(table: [u8; {n}], i: usize) -> u8 {{ table[i] }}\npub foreign fn f{k}(i: {t}) -> i32 {{\n    var table = [0u8; {n}]\n    let at = i as i32 + {n // 2 if signed else 0}\n    table[at as usize] = 7\n    at{k}(table, at as usize) as i32 * 100000 + at\n}}")
        for x in [n, n + 5, -1, -n - 1, 1 << 20, r.randrange(-(1 << 31), 1 << 31)]:
            self.test.append(f"same(app.f{k}({x}), {700000 + wrapped(x, t) + (n // 2 if signed else 0)}, 'f{k} of {t} {x}')")

    def listed(self, k):
        r = self.r
        t = r.choice(NUMBERS)
        fails = r.random() < 0.4
        self.failures += fails
        by = "0.5" if t[0] == "f" else str(r.randrange(1, 100))
        op = f"xs[i] * {by}" if t[0] == "f" else f"xs[i] *% {by}"
        self.dream.append(f"pub foreign fn f{k}(mut xs: [{t}], ys: [{t}], name: str) -> Vec<{t}>\n    needs Alloc\n{'    fails Empty' if fails else ''}\n{{\n    for i in 0..xs.len {{ xs[i] = {op} }}\n    {'if ys.len == 0 { fail Empty { why: name.to_string() } }' if fails else 'assert name.len < 1000000'}\n    var all: Vec<{t}> = []\n    for y in ys {{ all.push(y) }}\n    for x in xs {{ all.push(x) }}\n    all\n}}")
        for _ in range(5):
            xs, ys, name = self.items(t), self.items(t), self.text()
            after = [x * 0.5 if t[0] == "f" else wrapped(x * int(by), t) for x in xs]
            plain = r.random() < 0.3
            given = f"[{', '.join(js(x, t) for x in xs)}]" if plain else js(xs, f"[{t}]")
            wanted = f"[{', '.join(js(x, t) for x in after)}]" if plain else js(after, f"[{t}]")
            self.test.append(f"{{\n  const xs = {given}")
            call = f"app.f{k}(xs, {js(ys, f'[{t}]')}, {js(name, 'str')})"
            if fails and not ys:
                self.test.append(f"  assert.throws(() => {call}, e => e instanceof Failure)")
            else:
                self.test.append(f"  same({call}, {js(ys + after, f'[{t}]')}, 'f{k}')")
            self.test.append(f"  same(xs, {wanted}, 'f{k} changes')\n}}")

    def texts(self, k):
        r = self.r
        n = r.randrange(1, 4)
        names = [f"p{i}" for i in range(n)]
        between = r.choice(["", "-", "ß", "\ufeff"])
        front = r.choice(["", "", "\ufeff", "ä"])
        self.dream.append(f"pub foreign fn f{k}({', '.join(f'{x}: str' for x in names)}) -> String\n    needs Alloc\n{{\n    \"{front}{between.join('{' + x + '}' for x in names)}\"\n}}")
        for _ in range(6):
            all = [self.text() for _ in names]
            wanted = json.dumps(front) + "".join((f" + {json.dumps(between)}" if i else "") + f" + {json.dumps(x)}.toWellFormed()" for i, x in enumerate(all))
            self.test.append(f"same(app.f{k}({', '.join(json.dumps(x) for x in all)}), {wanted}, 'f{k}')")

    def cut(self, k):
        self.dream.append(f"pub foreign fn f{k}(text: str, from: usize) -> str {{ text[text.len -| from..] }}")
        for _ in range(4):
            text, n = self.text().encode("utf-16", "surrogatepass").decode("utf-16", "replace") if False else "".join(self.r.choice("ab yz") for _ in range(self.r.randrange(200))), self.r.randrange(200)
            self.test.append(f"same(app.f{k}({json.dumps(text)}, {n}), {json.dumps(text[max(0, len(text) - n):])}, 'f{k}')")

    def whole(self):
        for k in range(14):
            self.r.choice([self.passes, self.passes, self.passes, self.computes, self.beyond, self.listed, self.listed, self.texts, self.cut])(k)
        head = "@trusted\n\n" + ("foreign \"./page.js\"\n    needs ()\n{\n" + "\n".join(self.imports) + "\n}\n" if self.imports else "")
        shown = "@derive(Debug)\npub struct Empty { why: String }\n\npub foreign fn echo(text: str) -> String\n    needs Alloc\n{\n    text.to_string()\n}\n"
        return head + shown + "\n".join(self.dream) + "\nfn main() {}\n", "export const held = { got: null, gives: 0, nests: null, app: null }\n" + "\n".join(self.page) + "\n", HELP + "\n".join(self.test) + "\n"


def judge(seed):
    dream, page, test = Made(seed).whole()
    KEEP.mkdir(parents=True, exist_ok=True)
    folder = pathlib.Path(tempfile.mkdtemp(prefix=f"{seed}-", dir=KEEP))
    (folder / "made.dream").write_text(dream)
    (folder / "page.js").write_text(page)
    (folder / "test.mjs").write_text(test)
    (folder / "package.json").write_text('{"type": "module"}')
    for way in WAYS:
        b = subprocess.run([DREAM, "build", "-j", "1", "--no-cache", "--accept-assume", "--target=wasm32-web", *way, "-o", "made.wasm", "made.dream"], cwd=folder, capture_output=True, text=True, timeout=200)
        if b.returncode:
            return seed, f"{folder}: not built {way}: {b.stderr[:900]}"
        if random.Random(f"{seed}{way}").random() < RAISED:
            raise_heap(folder / "made.wasm")
        try:
            ran = subprocess.run(["node", "--no-warnings", "test.mjs"], cwd=folder, capture_output=True, text=True, timeout=100)
        except subprocess.TimeoutExpired:
            return seed, f"{folder}: no end {way}"
        if ran.returncode:
            return seed, f"{folder}: {way}: {ran.stdout[:900]} {ran.stderr[:600]}"
    shutil.rmtree(folder, ignore_errors=True)
    return seed, None


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: borders.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        bad = [why for _, why in pool.map(judge, range(first, first + count)) if why]
    for why in bad[:8]:
        print(why)
    print(f"{count} pages, {len(bad)} failed")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
