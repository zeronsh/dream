import concurrent.futures
import os
import pathlib
import platform
import random
import shutil
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM") or sys.exit("DREAM must name the compiler")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or sys.exit("DREAM_FUZZ_KEEP must name a directory for the programs"))
STRUCTS = 60
OTHER = os.environ.get("DREAM_FUZZ_TARGET", "")
FOR_OTHER = [f"--target={OTHER}"] if OTHER and not OTHER.startswith(platform.machine()) else []
COMPILER = f"{OTHER}-gnu-gcc" if FOR_OTHER else "cc"
MACHINE = "qemu-" + OTHER.split("-")[0]
RUNNER = [MACHINE] if FOR_OTHER and shutil.which(MACHINE) else []
SHARED = "dylib" if sys.platform == "darwin" else "so"
HERE = "@loader_path" if sys.platform == "darwin" else "$ORIGIN"
WHOLE = {"u8": ("uint8_t", 1), "u16": ("uint16_t", 2), "u32": ("uint32_t", 4), "u64": ("uint64_t", 8), "i8": ("int8_t", 1), "i16": ("int16_t", 2), "i32": ("int32_t", 4), "i64": ("int64_t", 8)}
POINTER = "Option<ptr<u8>>"
OTHER = {"f32": ("float", 4), "f64": ("double", 8), POINTER: ("uint8_t *", 8)}


class Field:
    def __init__(self, name, ty, count=None, bits=None):
        self.name, self.ty, self.count, self.bits = name, ty, count, bits

    def size(self):
        return 1 if self.ty == "bool" else (WHOLE | OTHER)[self.ty][1]

    def in_c(self):
        ty = "_Bool" if self.ty == "bool" else (WHOLE | OTHER)[self.ty][0]
        name = "" if self.name == "_" else self.name
        return f"{ty} {name}" + (f"[{self.count}]" if self.count else f" : {self.bits}" if self.bits is not None else "") + ";"

    def in_dream(self):
        if self.ty == POINTER:
            return f"{self.name}: " + (POINTER if self.name in ("f1", "f3", "f5") else "ptr<u8>?")
        ty = f"[{self.ty}; {self.count}]" if self.count else self.ty
        return (f"@bits({self.bits}) " if self.bits is not None else "") + f"{self.name}: {ty}"

    def value(self, r):
        if self.ty == "bool":
            return r.randrange(2)
        bits = self.bits if self.bits is not None else self.size() * 8
        low, high = (-(1 << bits - 1), (1 << bits - 1) - 1) if self.ty[0] == "i" else (0, (1 << bits) - 1)
        return r.choice([low, high, r.randint(low, high), r.randint(low, high)])

    def shown(self, value):
        return ("true" if value else "false") if self.ty == "bool" else f"({value})" if value > -(1 << 63) else "i64.MIN"


def beside_a_float(r):
    fields = [Field("f0", r.choice(["f32", "f64"]))]
    for i in range(1, r.randint(2, 4)):
        ty = r.choice(["u8", "i16", "u32", "i32", "i64", "bool"])
        most = 1 if ty == "bool" else WHOLE[ty][1] * 8
        fields.append(Field(f"f{i}", ty, bits=None if i > 1 and r.random() < 0.3 else r.randint(1, most)))
    if r.random() < 0.3:
        fields.append(fields.pop(0))
    return fields, False


def leaves_a_gap_beside_a_float(fields):
    at, whole, gaps, open_gap = 0, set(), set(), None
    for f in fields:
        unit = f.size() * 8
        if f.bits is not None:
            first = at if f.bits and at // unit == (at + f.bits - 1) // unit else -(-at // unit) * unit
            if first > at:
                open_gap = (at, first)
            end = first + f.bits
        else:
            if open_gap:
                gaps.add(open_gap)
            first, open_gap = -(-at // unit) * unit, None
            end = first + unit * (f.count or 1)
        if f.bits != 0 and f.name != "_" and f.ty not in ("f32", "f64"):
            whole.update(range(first // 64, (end + 63) // 64))
        at = end
    return at <= 128 and any(a // 64 not in whole for a, _ in gaps)


def struct(r):
    while True:
        fields, packed = any_struct(r)
        if packed or not leaves_a_gap_beside_a_float(fields):
            return fields, packed


def any_struct(r):
    if r.random() < 0.25:
        return beside_a_float(r)
    fields = []
    for i in range(r.randint(1, 9)):
        kind = r.random()
        name = f"f{i}"
        if kind < 0.2:
            fields.append(Field(name, r.choice(list(WHOLE))))
        elif kind < 0.27:
            fields.append(Field(name, "u8", count=r.randint(1, 9)))
        elif kind < 0.33:
            fields.append(Field(name, r.choice(list(OTHER))))
        else:
            ty = r.choice([*WHOLE, "u32", "i32", "bool"])
            most = 1 if ty == "bool" else WHOLE[ty][1] * 8
            bits = r.choice([1, most, r.randint(1, most), min(r.randint(1, 7), most)])
            if r.random() < 0.15:
                name, bits = "_", r.choice([0, bits])
            fields.append(Field(name, ty, bits=bits))
    named = [f for f in fields if f.name != "_"]
    if not any(f.bits for f in named):
        fields.append(Field("last", "u32", bits=r.randint(1, 31)))
        named.append(fields[-1])
    most = max(f.size() for f in named)
    has_floats = any(f.ty in ("f32", "f64") for f in named)
    fields = [f for f in fields if f.name != "_" or f.size() <= most and not has_floats]
    if any(f.name == "_" and f.bits for f in fields):
        fields.append(Field("large", "u8", count=17))
    packed = r.random() < 0.2
    if packed:
        fields = [f for f in fields if f.bits != 0 or f.size() == 1]
    return fields, packed


def written(r):
    c, imports, types, body = ["#include <stdint.h>"], [], [], []
    for k in range(STRUCTS):
        fields, packed = struct(r)
        c.append(f"struct {'__attribute__((packed)) ' if packed else ''}S{k} {{ {' '.join(f.in_c() for f in fields)} }};")
        c.append(f"int64_t size{k}(void) {{ return sizeof(struct S{k}) * 100 + _Alignof(struct S{k}); }}")
        c.append(f"struct S{k} same{k}(int64_t a, struct S{k} s, int64_t b) {{ if (a != 5 || b != 6) __builtin_trap(); return s; }}")
        types.append(("@packed " if packed else "") + f"foreign struct S{k} {{\n" + "".join(f"    {f.in_dream()}\n" for f in fields) + "}\n")
        imports += [f"fn size{k}() -> i64", f"fn same{k}(a: i64, s: S{k}, b: i64) -> S{k}"]
        named = [f for f in fields if f.name != "_"]
        seen = [f for f in named if f.ty in WHOLE and not f.count or f.ty == "bool"]
        for f in seen:
            c.append(f"int64_t get{k}_{f.name}(const struct S{k} *p) {{ return (int64_t)p->{f.name}; }}")
            c.append(f"void set{k}_{f.name}(struct S{k} *p, int64_t v) {{ p->{f.name} = v; }}")
            imports += [f"fn get{k}_{f.name}(p: view S{k}) -> i64", f"fn set{k}_{f.name}(mut p: S{k}, v: i64)"]
        read = lambda f, s: f"{s}.{f.name}{'()' if f.bits is not None else ''}"
        number = lambda f, s: f"one({read(f, s)})" if f.ty == "bool" else f"({read(f, s)} as i64)"
        given = {f.name: f.value(r) for f in seen}
        rest = lambda f: f"[7; {f.count}]" if f.count else "None" if f.ty == POINTER else "1.5"
        out = [f"    expected({k}, 0, size{k}(), (size_of<S{k}>() * 100 + align_of<S{k}>()) as i64)"]
        out.append(f"    var s = S{k}.new({', '.join(f'{f.name}: ' + (f.shown(given[f.name]) if f in seen else rest(f)) for f in named if f.ty != POINTER)})")

        def compared(s, step):
            for f in seen:
                wanted = f"({f.shown(given[f.name])} as {f.ty} as i64)" if f.ty != "bool" else str(given[f.name])
                out.append(f"    expected({k}, {step}, {number(f, s)}, {wanted})")
                out.append(f"    expected({k}, {step + 1}, get{k}_{f.name}({s}), {wanted})")

        compared("s", 1)
        for f in r.sample(seen, len(seen)):
            given[f.name] = f.value(r)
            v = f.shown(given[f.name])
            if r.random() < 0.6:
                out.append(f"    s.set_{f.name}({v})" if f.bits is not None else f"    s.{f.name} = {v}")
            else:
                out.append(f"    set{k}_{f.name}(mut s, {'one(' + v + ')' if f.ty == 'bool' else v + ' as ' + f.ty + ' as i64'})")
            if r.random() < 0.5:
                compared("s", 3)
        out.append(f"    let t = same{k}(5, s, 6)")
        compared("t", 5)
        for f in named:
            if f not in seen:
                out.append(f"    assert t.{f.name} is None" if f.ty == POINTER else f"    assert t.{f.name} == {rest(f)}")
        body.append(f"@noinline\nfn check{k}()\n    needs Foreign, Out\n{{\n" + "\n".join(out) + "\n}\n")
    head = "@trusted\n\nuse std.c.Foreign\nuse std.intrinsics.{align_of, size_of}\n\n"
    helpers = "fn one(b: bool) -> i64 { if b { 1 } else { 0 } }\n\nfn expected(k: i64, step: i64, got: i64, wanted: i64)\n    needs Out\n{\n    if got != wanted {\n        Out.println(\"struct {k}, step {step}: {got} instead of {wanted}\")\n        panic(\"wrong\")\n    }\n}\n\n"
    calls = "fn main()\n    needs Foreign, Out\n{\n" + "".join(f"    check{k}()\n" for k in range(STRUCTS)) + "}\n"
    foreign = "foreign \"fuzzed\" {\n" + "".join(f"    {i}\n" for i in imports) + "}\n\n"
    return "\n".join(c) + "\n", head + "\n".join(types) + "\n" + foreign + helpers + "\n".join(body) + "\n" + calls


def attempt(folder, command, limit=120):
    try:
        done = subprocess.run(command, capture_output=True, text=True, timeout=limit, cwd=folder)
    except subprocess.TimeoutExpired:
        return f"never ends: {' '.join(map(str, command))}"
    return None if done.returncode == 0 else f"{' '.join(map(str, command))} -> {done.returncode}\n{done.stdout[-1500:]}{done.stderr[:2500]}"


def judge(seed):
    r = random.Random(seed)
    folder = KEEP / f"bits-{seed}"
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir(parents=True)
    c, dream = written(r)
    (folder / "fuzzed.c").write_text(c)
    (folder / "made.dream").write_text(dream)
    made = [DREAM, "build", "made.dream", "--accept-assume", "--no-cache", "--library-path=.", f"--rpath={HERE}", *FOR_OTHER, *["-O"] * (seed % 2), "-o", "run"]
    for step in [[COMPILER, "-w", r.choice(["-O0", "-O2"]), "-shared", "-fPIC", "fuzzed.c", "-o", f"libfuzzed.{SHARED}"], made, [*RUNNER, "./run"]]:
        failed = attempt(folder, step)
        if failed:
            return seed, failed
    shutil.rmtree(folder, ignore_errors=True)
    return seed, None


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: bits.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        bad = [x for x in pool.map(judge, range(first, first + count)) if x[1]]
    print(f"{count} programs, {STRUCTS * count} structs: {len(bad)} failed")
    for seed, said in bad[:8]:
        print(f"{KEEP / f'bits-{seed}'}: {said[:1500]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
