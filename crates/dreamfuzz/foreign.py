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
SIGNATURES = 150
SMALLER = os.environ.get("DREAM_FUZZ_OPTIMIZED", "-O")
APPLE = platform.machine() == "arm64"
LINUX_ON_ARM = platform.machine() == "aarch64" or os.environ.get("DREAM_FUZZ_TARGET") == "aarch64-linux"
RISCV = platform.machine() == "riscv64" or os.environ.get("DREAM_FUZZ_TARGET") == "riscv64-linux"
OTHER = "riscv64" if RISCV else "aarch64"
FOR_OTHER = [f"--target={OTHER}-linux"] if (LINUX_ON_ARM or RISCV) and platform.machine() != OTHER else []
EMULATOR = [f"qemu-{OTHER}"] if FOR_OTHER and shutil.which(f"qemu-{OTHER}") else []
ARM = APPLE or LINUX_ON_ARM
X86 = not ARM and not RISCV
SHARED = "dylib" if APPLE else "so"
HERE = "@loader_path" if APPLE else "$ORIGIN"
WINDOWS = os.name == "nt" or os.environ.get("DREAM_FUZZ_TARGET") == "x86_64-windows"
ON_WINDOWS = os.name == "nt"
WITH_CL = ON_WINDOWS and not os.environ.get("DREAM_FUZZ_GCC")
COMPILERS = ["cl"] if WITH_CL else ["x86_64-w64-mingw32-gcc", "clang --target=x86_64-w64-mingw32"] if WINDOWS else ["clang"] if APPLE else [f"{OTHER}-linux-gnu-gcc", f"clang --target={OTHER}-linux-gnu"] if FOR_OTHER else ["gcc", "clang"]
if LINUX_ON_ARM:
    COMPILERS[1] += " -fno-global-isel"
MEMBERS_OF_CL = {"v4f32": ("__m128", "m128_f32"), "v2f64": ("__m128d", "m128d_f64"), "v4i32": ("__m128i", "m128i_i32"), "v16u8": ("__m128i", "m128i_u8"), "v8f32": ("__m256", "m256_f32"), "v4i64": ("__m256i", "m256i_i64")}
INTS = {"i8": ("int8_t", 8, True), "i16": ("int16_t", 16, True), "i32": ("int32_t", 32, True), "i64": ("int64_t", 64, True), "isize": ("ptrdiff_t", 64, True), "u8": ("uint8_t", 8, False), "u16": ("uint16_t", 16, False), "u32": ("uint32_t", 32, False), "u64": ("uint64_t", 64, False), "usize": ("size_t", 64, False)}
SAVED = ["rbx", "rbp", "r12", "r13", "r14", "r15"]


def cl_changes_as_float(v):
    return v & 0x7FC00000 == 0x7F800000 and v & 0x3FFFFF != 0


class Int:
    def __init__(self, name):
        self.dream, (self.c, self.bits, self.signed) = name, INTS[name]
        self.size = self.align = self.bits // 8

    def value(self, r):
        low, high = (-(1 << self.bits - 1), (1 << self.bits - 1) - 1) if self.signed else (0, (1 << self.bits) - 1)
        v = r.choice([0, 1, high, low + (self.bits == 64 and self.signed), r.randint(low + 1, high), r.randint(low + 1, high), r.randint(max(low, -100), 100)])
        return v & ~0x7F800000 if WITH_CL and self.bits == 32 and cl_changes_as_float(v) else v

    def in_dream(self, v):
        return f"({v}{self.dream})" if v < 0 else f"{v}{self.dream}"

    def in_c(self, v):
        return f"(({self.c}){v}{'' if self.signed else 'u'}{'ll' if self.bits == 64 else ''})"

    def tests(self, at, v, g):
        return [f"{at} == {self.in_dream(v)}"]

    def c_tests(self, at, v):
        return [f"{at} == {self.in_c(v)}"]

    def promoted(self):
        return "int" if self.bits < 32 else self.c


class Float:
    def __init__(self, bits):
        self.dream, self.c, self.size = f"f{bits}", {32: "float", 64: "double"}[bits], bits // 8
        self.align = self.size

    def value(self, r):
        return r.choice([0.0, 1.0, -1.5, r.randint(-1 << 20, 1 << 20) / 8, r.randint(-1000, 1000) / 4])

    def in_dream(self, v):
        return f"({v}{self.dream})" if v < 0 else f"{v}{self.dream}"

    def in_c(self, v):
        return f"({v}{'f' if self.size == 4 else ''})"

    def tests(self, at, v, g):
        return [f"{at} == {self.in_dream(v)}"]

    def c_tests(self, at, v):
        return [f"{at} == {self.in_c(v)}"]

    def promoted(self):
        return "double"


class Bool:
    dream, c, size, align = "bool", "bool", 1, 1

    def value(self, r):
        return r.random() < 0.5

    def in_dream(self, v):
        return "true" if v else "false"

    def in_c(self, v):
        return "true" if v else "false"

    def tests(self, at, v, g):
        return [at if v else f"!{at}"]

    def c_tests(self, at, v):
        return [f"{at} == {self.in_c(v)}"]

    def promoted(self):
        return "int"


class Pointer:
    size = align = 8

    def __init__(self, may_be_null):
        self.may_be_null = may_be_null
        self.dream, self.c = "ptr<u8>?" if may_be_null else "ptr<u8>", "uint8_t *"

    def value(self, r):
        return None if self.may_be_null and r.random() < 0.4 else r.randrange(1, 1 << 40)

    def in_dream(self, v):
        if v is None:
            return "None"
        return f"Some(pointer({v}))" if self.may_be_null else f"pointer({v})"

    def in_c(self, v):
        return f"((uint8_t *){v or 0}ull)"

    def tests(self, at, v, g):
        return [f"address({at}) == {v or 0}"] if self.may_be_null else [f"{at}.address() == {v}"]

    def c_tests(self, at, v):
        return [f"{at} == {self.in_c(v)}"]

    def promoted(self):
        return self.c


class Text:
    dream, c, size, align = "CStr", "const char *", 8, 8

    def value(self, r):
        return "".join(r.choice("abcdefg XYZ") for _ in range(r.randrange(12)))

    def in_dream(self, v):
        return f'"{v}"'

    def in_c(self, v):
        return f'"{v}"'

    def tests(self, at, v, g):
        return [f'same_text({at}, "{v}")']

    def c_tests(self, at, v):
        return [f'!strcmp({at}, "{v}")']

    def promoted(self):
        return self.c


class Number(Int):
    def __init__(self, name, of):
        super().__init__(of)
        self.name, self.of, self.dream, self.c = name, of, name, name

    def in_dream(self, v):
        return f"{self.name} {{ code: {v} }}"

    def tests(self, at, v, g):
        return [f"{at}.code == {f'({v})' if v < 0 else v}"]

    def declared(self):
        return f"foreign enum {self.name}: {self.of} {{ FIRST = 1, SECOND }}\n"

    def declared_in_c(self):
        return f"typedef {INTS[self.of][0]} {self.name};\n"


class Vector:
    def __init__(self, of, lanes):
        self.of, self.lanes = of, lanes
        self.size = self.align = of.size * lanes
        self.dream, self.c = f"Simd<{of.dream}, {lanes}>", f"v{lanes}{of.dream}"

    def value(self, r):
        return [self.of.value(r) for _ in range(self.lanes)]

    def in_dream(self, v):
        return f"Simd.load([{', '.join(self.of.in_dream(x) for x in v)}])"

    def in_c(self, v):
        items = ", ".join(self.of.in_c(x) for x in v)
        return f"make_{self.c}({items})" if WITH_CL else f"(({self.c}){{{items}}})"

    def declared_in_c(self):
        if not WITH_CL:
            return f"typedef {self.of.c} {self.c} __attribute__((vector_size({self.size})));\n"
        of, member = MEMBERS_OF_CL[self.c]
        given = ", ".join(f"{self.of.c} a{i}" for i in range(self.lanes))
        stored = " ".join(f"v.{member}[{i}] = a{i};" for i in range(self.lanes))
        return f"typedef {of} {self.c};\nstatic {self.c} make_{self.c}({given}) {{ {self.c} v; {stored} return v; }}\n"

    def tests(self, at, v, g):
        return [f"{at}.lane({i}) == {self.of.in_dream(x)}" for i, x in enumerate(v)]

    def c_tests(self, at, v):
        member = f".{MEMBERS_OF_CL[self.c][1]}" if WITH_CL else ""
        return [f"{at}{member}[{i}] == {self.of.in_c(x)}" for i, x in enumerate(v)]

    def promoted(self):
        return self.c


class Array:
    def __init__(self, of, n):
        self.of, self.n, self.size, self.align = of, n, of.size * n, of.align
        self.dream = f"[{of.dream}; {n}]"

    def value(self, r):
        return [self.of.value(r) for _ in range(self.n)]

    def in_dream(self, v):
        return f"[{', '.join(self.of.in_dream(x) for x in v)}]"

    def in_c(self, v):
        return f"{{{', '.join(self.of.in_c(x) for x in v)}}}"

    def tests(self, at, v, g):
        t = g.bound(at)
        return [x for i, e in enumerate(v) for x in self.of.tests(f"{t}[{i}]", e, g)]

    def c_tests(self, at, v):
        return [x for i, e in enumerate(v) for x in self.of.c_tests(f"{at}[{i}]", e)]


def holds_a_bool(t):
    return isinstance(t, Bool) or isinstance(t, Array) and holds_a_bool(t.of) or isinstance(t, Struct) and any(holds_a_bool(f) for _, f in t.fields)


def gcc_reads_nothing(t):
    return isinstance(t, Struct) and (t.union and has_vector(t) or any(gcc_reads_nothing(f) for _, f in t.fields))


def has_vector(t):
    return isinstance(t, Vector) or isinstance(t, Array) and has_vector(t.of) or isinstance(t, Struct) and any(has_vector(f) for _, f in t.fields)


def floats(t, at=0):
    if isinstance(t, Array):
        return [x for i in range(t.n) for x in floats(t.of, at + i * t.of.size)]
    if isinstance(t, Struct):
        return [x for (_, f), o in zip(t.fields, t.offsets) for x in floats(f, at + o)]
    return [(at, t.size)] if isinstance(t, Float) else []


def clang_loses_half(fields):
    stored = max((t for _, t in fields), key=lambda t: (t.align, t.size))
    kept, all_floats = set(floats(stored)), {x for _, t in fields for x in floats(t)}
    return any((e, 4) in kept and (e + 4, 4) not in kept and ((e, 8) in all_floats or (e + 4, 4) in all_floats) for e in (0, 8))


def cl_starts_at_the_wrong_place(last_fixed):
    return WITH_CL and isinstance(last_fixed, Struct)


class Struct:
    def __init__(self, name, fields, packed, align, union):
        self.name, self.fields, self.packed, self.least, self.union = name, fields, packed, align, union
        self.dream = self.c = name
        self.align = max([1 if packed else t.align for _, t in fields] + [align])
        at, self.offsets = 0, []
        for _, t in fields:
            if union:
                self.offsets.append(0)
                at = max(at, t.size)
                continue
            a = 1 if packed else t.align
            self.offsets.append(-(-at // a) * a)
            at = self.offsets[-1] + t.size
        self.size = -(-at // self.align) * self.align

    def value(self, r):
        if self.union:
            k = r.randrange(len(self.fields))
            return k, self.fields[k][1].value(r)
        return [t.value(r) for _, t in self.fields]

    def in_dream(self, v):
        if self.union:
            f, t = self.fields[v[0]]
            return f"{self.name}.of_{f}({t.in_dream(v[1])})"
        return f"{self.name} {{ {', '.join(f'{f}: {t.in_dream(x)}' for (f, t), x in zip(self.fields, v))} }}"

    def in_c(self, v):
        if self.union:
            f, t = self.fields[v[0]]
            return f"(({self.c}){{.{f} = {t.in_c(v[1])}}})"
        return f"(({self.c}){{{', '.join(f'.{f} = {t.in_c(x)}' for (f, t), x in zip(self.fields, v))}}})"

    def tests(self, at, v, g):
        if self.union:
            f, t = self.fields[v[0]]
            return t.tests(g.bound(f"{at}.{f}()"), v[1], g)
        return [x for (f, t), e in zip(self.fields, v) for x in t.tests(f"{at}.{f}", e, g)]

    def c_tests(self, at, v):
        if self.union:
            f, t = self.fields[v[0]]
            return t.c_tests(f"{at}.{f}", v[1])
        return [x for (f, t), e in zip(self.fields, v) for x in t.c_tests(f"{at}.{f}", e)]

    def promoted(self):
        return self.c

    def declared(self):
        marks = ("@packed\n" if self.packed else "") + (f"@align({self.least})\n" if self.least > 1 else "")
        fields = "".join(f"    {f}: {t.dream}\n" for f, t in self.fields)
        return f"{marks}pub foreign {'union' if self.union else 'struct'} {self.name} {{\n{fields}}}\n"

    def declared_in_c(self):
        marks = ["packed"] * self.packed + [f"aligned({self.least})"] * (self.least > 1)
        fields = "".join(f"    {t.of.c} {f}[{t.n}];\n" if isinstance(t, Array) else f"    {t.c} {f};\n" for f, t in self.fields)
        word = "union" if self.union else "struct"
        if WITH_CL:
            aligned = f"__declspec(align({self.least})) " if self.least > 1 else ""
            text = f"typedef {word} {aligned}{self.name} {{\n{fields}}} {self.name};\n"
            return f"#pragma pack(push, 1)\n{text}#pragma pack(pop)\n" if self.packed else text
        return f"typedef {word} {f'__attribute__(({chr(44).join(marks)})) ' if marks else ''}{self.name} {{\n{fields}}} {self.name};\n"


class Batch:
    def __init__(self, seed):
        self.r = r = random.Random(seed)
        self.wide = r.random() < 0.15
        self.library = r.random() < 0.4 and not WITH_CL
        self.optimized = r.random() < 0.6
        self.compiler = r.choice(COMPILERS)
        self.c_level = r.choice(["-O0", "-O2", "-O2"])
        self.lets, self.names = [], 0
        self.scalars = [Int(n) for n in INTS] + [Float(32), Float(64), Float(32), Float(64), Bool(), Pointer(False), Pointer(True)]
        self.numbers = [Number(f"N{k}", r.choice(list(INTS))) for k in range(3)]
        self.vectors = [Vector(Float(32), 4), Vector(Float(64), 2), Vector(Int("i32"), 4), Vector(Int("u8"), 16)] + [Vector(Float(32), 8), Vector(Int("i64"), 4)] * self.wide
        self.structs = []
        for k in range(40):
            self.structs.append(self.struct(f"S{k}"))

    def bound(self, value):
        self.names += 1
        self.lets.append(f"    let t{self.names} = {value}\n")
        return f"t{self.names}"

    def struct(self, name):
        r = self.r
        union, packed = r.random() < 0.12, r.random() < 0.15
        most = r.choice([4, 8, 12, 16, 16, 16, 24, 32, 64, 64, 200])
        scalars = r.choice([self.scalars, self.scalars, [Float(32)], [Float(64)], [Float(32), Float(64)], [Int("i32"), Float(32)], [Int("u8"), Int("i16")]])
        fields, at = [], 0
        for k in range(r.choice([1, 1, 2, 2, 3, 3, 4, 5, 8, 16])):
            kind = r.randrange(20)
            t = r.choice(scalars)
            if kind < 3 and self.structs:
                t = r.choice(self.structs)
            elif kind < 5:
                t = Array(r.choice(scalars), r.randrange(1, 6))
            elif kind == 5 and not packed:
                t = r.choice(self.vectors[:4])
            elif kind == 6:
                t = r.choice(self.numbers)
            if union and (X86 and (t.align > 16 or most > 16 and has_vector(t)) or holds_a_bool(t)):
                continue
            if at + t.size > most:
                continue
            at += t.size
            fields.append((f"f{k}", t))
        packed = packed and not (WINDOWS and any(t.align >= 16 for _, t in fields))
        fields = fields or [("f", r.choice([Int("i32"), Float(32), Int("u8")]))]
        if union and X86 and clang_loses_half(fields):
            fields = fields[:1]
        return Struct(name, fields, packed and not union, r.choice([1] * 18 + [16, 16 if union else 32]), union)

    def ty(self, result=False):
        r = self.r
        kind = r.randrange(20)
        if kind < 7:
            return r.choice(self.structs)
        if kind == 7:
            return r.choice(self.vectors[:4] if result and X86 else self.vectors)
        if kind == 8:
            return r.choice(self.numbers)
        if kind == 9:
            return Text()
        return r.choice(self.scalars)

    def signature(self):
        r = self.r
        count = r.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24])
        ret = None if r.random() < 0.1 else self.ty(True)
        args = [self.ty() for _ in range(count)]
        regs = 0
        for i, t in enumerate(args if X86 else []):
            if isinstance(t, Struct) and t.align > 16:
                args[i] = Float(32)
            if isinstance(t, Vector) and t.size == 32:
                regs += 1
                if regs > 1 or i > 3:
                    args[i] = Float(64)
        return args, ret

    def dream_tests(self, tests, what):
        lets, self.lets = "".join(self.lets), []
        return lets + "".join(f"    if !({t}) {{ wrong({what[0]}, {what[1]}, {k}) }}\n" for k, t in enumerate(tests))

    def written(self):
        r = self.r
        dream, c, runs, checks, exports = [], [], [], [], []
        imports, externs = [], []
        for i in range(SIGNATURES):
            args, ret = self.signature()
            values, result = [t.value(r) for t in args], ret and ret.value(r)
            variadic = r.random() < 0.15 and args and not any(isinstance(t, Vector) and t.size == 32 and X86 or isinstance(t, Struct) and t.align >= (16 if X86 else 32) for t in args)
            fixed = r.randrange(1, len(args) + 1) if variadic else len(args)
            if variadic and (cl_starts_at_the_wrong_place(args[fixed - 1]) or LINUX_ON_ARM and any(map(gcc_reads_nothing, args[fixed:]))):
                variadic, fixed = False, len(args)
            c_ret = ret.c if ret else "void"
            params = ", ".join([f"{t.c} a{k}" for k, t in enumerate(args[:fixed])] + ["..."] * bool(variadic)) or "void"
            body = f"    va_list more;\n    va_start(more, a{fixed - 1});\n" * bool(variadic)
            for k, t in enumerate(args[fixed:], fixed):
                body += f"    {t.c} a{k} = ({t.c})va_arg(more, {t.promoted()});\n" if not isinstance(t, (Struct, Vector)) else f"    {t.c} a{k} = va_arg(more, {t.c});\n"
            body += "".join(f"    if (!({x})) wrong({i}, {k}, {n});\n" for k, (t, v) in enumerate(zip(args, values)) for n, x in enumerate(t.c_tests(f"a{k}", v)))
            body += "    va_end(more);\n" * bool(variadic) + (f"    return {ret.in_c(result)};\n" if ret else "")
            if WINDOWS:
                c.append(f"{c_ret} real_f{i}({params}) {{\n{body}}}\n")
            else:
                c.append(f'__asm__("{ENTRY.format(i=i)}");\n__attribute__((visibility("hidden"))) {c_ret} real_f{i}({params}) {{\n{body}}}\n')
            by_mode = ", ".join([f"a{k}: {t.dream}" for k, t in enumerate(args[:fixed])] + ["..."] * bool(variadic))
            imports.append(f"    fn f{i}({by_mode})" + (f" -> {ret.dream}" if ret else "") + "\n")
            lets = "".join(f"    let a{k}: {t.dream} = {t.in_dream(v)}\n" for k, (t, v) in enumerate(zip(args, values)))
            given = ", ".join(f"a{k}" for k in range(len(args)))
            tests = ret.tests("back", result, self) if ret else []
            call = f"f{i}({given})"
            text = f"fn call{i}()\n    needs Foreign\n{{\n{lets}    {f'let back = {call}' if ret else call}\n{self.dream_tests(tests, (i, 100))}}}\n"
            dream.append(text)
            runs.append(f"    call{i}()\n")
            args, ret = self.signature()
            values, result = [t.value(r) for t in args], ret and ret.value(r)
            c_ret = ret.c if ret else "void"
            params = [f"a{k}: {t.dream}" for k, t in enumerate(args)]
            tests = "".join(self.dream_tests(t.tests(f"a{k}", v, self), (i, k + 200)) for k, (t, v) in enumerate(zip(args, values)))
            answer = f"    {ret.in_dream(result)}\n" if ret else ""
            c_args = ", ".join(t.in_c(v) for t, v in zip(args, values))
            c_tests = "".join(f"    if (!({x})) wrong({i}, 300, {n});\n" for n, x in enumerate(ret.c_tests("back", result))) if ret else ""
            is_closure = not self.library and r.random() < 0.3
            tys = [t.c for t in args]
            dream_tys = [t.dream for t in args]
            if is_closure:
                at = r.randrange(len(args) + 1)
                tys.insert(at, "void *")
                dream_tys.insert(at, "user")
                split = [t.in_c(v) for t, v in zip(args, values)]
                c_args = ", ".join(split[:at] + ["user"] + split[at:])
            pointer = f"{c_ret} (*)({', '.join(tys) or 'void'})"
            call = f"(({pointer})probe)({c_args})"
            drive = f"    {f'{c_ret} back = {call}' if ret else call};\n{c_tests}"
            dream_ret = f" -> {ret.dream}" if ret else ""
            if self.library:
                dream.append(f"pub foreign fn g{i}({', '.join(params)}){dream_ret}\n    needs Foreign\n{{\n{tests}{answer}}}\n")
                checks.append(f"static void check{i}(void) {{\n    aim((void *)g{i});\n{drive}}}\n")
                exports.append(f"    check{i}();\n")
            elif is_closure:
                imports.append(f"    fn drive{i}(callback: fn({', '.join(dream_tys)}){dream_ret}, user)\n")
                c.append(f"void drive{i}(void *callback, void *user) {{\n    target = callback;\n{drive}}}\n")
                names = ", ".join(f"a{k}" for k in range(len(args)))
                dream.append(f"fn turn{i}()\n    needs Foreign\n{{\n    var calls = 0\n    drive{i}(|{names}| {{\n    calls += 1\n{tests}{answer}    }})\n    if calls != 1 {{ wrong({i}, 400, 0) }}\n}}\n")
                runs.append(f"    turn{i}()\n")
            else:
                imports.append(f"    fn drive{i}(callback: foreign fn({', '.join(dream_tys)}){dream_ret})\n")
                c.append(f"void drive{i}(void *callback) {{\n    target = callback;\n{drive}}}\n")
                dream.append(f"foreign fn g{i}({', '.join(params)}){dream_ret}\n    needs Foreign\n{{\n{tests}{answer}}}\n")
                runs.append(f"    drive{i}(g{i})\n")
        return self.in_c(c), self.in_dream(dream, imports, runs), self.main_in_c(checks, exports)

    def types(self):
        return self.numbers + self.structs

    def in_c(self, parts):
        types = "".join(t.declared_in_c() for t in self.vectors + self.types())
        if WINDOWS:
            return HEAD_ON_WINDOWS + types + PROBE_ON_WINDOWS + "\n".join(parts)
        return HEAD + types + PROBE + "\n".join(parts)

    def in_dream(self, parts, imports, runs):
        types = "".join(t.declared() + "\n" for t in self.types())
        chunks = [runs[k:k + 25] for k in range(0, len(runs), 25)]
        parts += [f"fn part{k}()\n    needs Foreign\n{{\n{''.join(c)}}}\n" for k, c in enumerate(chunks)]
        every = "".join(f"    part{k}()\n" for k in range(len(chunks)))
        parts.append(f"fn all()\n    needs Foreign\n{{\n{every}}}\n")
        if self.library:
            parts.append("pub foreign fn all_calls()\n    needs Foreign\n{\n    all()\n}\n")
        else:
            parts.append(DREAM_MAIN)
        block = f'foreign "fuzzed" {{\n    fn wrong(which: i32, at: i32, test: i32)\n    fn failures() -> i32\n    fn pointer(address: usize) -> ptr<u8>\n{"".join(imports)}}}\n\n'
        return DREAM_HEAD + types + block + "\n".join(parts)

    def main_in_c(self, checks, exports):
        if not self.library:
            return None
        vectors = "".join(v.declared_in_c() for v in self.vectors)
        extern = "void aim(void *);\nvoid probe(void);\nvoid wrong(int, int, int);\nint failures(void);\n"
        body = "    all_calls();\n" + "".join(exports)
        thread = f"static void *all(void *x) {{\n{body}    return x;\n}}\n"
        return HEAD + '#include "made.h"\n' + vectors + extern + "\n".join(checks) + thread + "int main(void) {\n    all(0);\n    pthread_t t;\n    pthread_create(&t, 0, all, 0);\n    pthread_join(t, 0);\n    all(0);\n    if (!failures()) puts(\"fine\");\n    return failures() != 0;\n}\n"


HEAD = "#include <pthread.h>\n#include <stdarg.h>\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n"
VALUES = {r: 0x1111111111111111 * (k + 3) + k for k, r in enumerate(SAVED)}
SPOILED = ["rcx", "rsi", "rdi", "r8", "r9"]
PROBE = """
static int failed;
void wrong(int which, int at, int test) {
    if (failed++ < 20) printf("wrong: signature %d, place %d, test %d\\n", which, at, test);
    fflush(stdout);
}
int failures(void) { return failed; }
void *pointer(size_t address) { return (void *)address; }
void probe(void);
__attribute__((visibility("hidden"))) void *volatile target;
void aim(void *at) { target = at; }
__attribute__((visibility("hidden"))) uint64_t shadow[7 * 1000], *top = shadow;
__attribute__((visibility("hidden"))) void changed(void) { wrong(-1, 0, 0); }
__attribute__((visibility("hidden"))) void askew(void) { wrong(-2, 0, 0); }
__asm__(".globl probe\\n.type probe,@function\\nprobe:\\nprobing:\\n"
"""
ENTRY = ".globl f{i}\\n.type f{i},@function\\nf{i}: leaq real_f{i}(%rip), %r11\\n movq %r11, target(%rip)\\n jmp probing\\n"
ON_X86 = [
    "leaq 8(%rsp), %r11", "testb $15, %r11b", "jz 1f", "pushq %rax", "pushq %rdi", "pushq %rsi", "pushq %rdx", "pushq %rcx", "pushq %r8", "pushq %r9", "movq %rsp, %r11", "andq $-16, %rsp", "pushq %r11", "subq $8, %rsp", "call askew", "ud2", "1:",
    "movq top(%rip), %r10", "addq $56, top(%rip)", *[f"movq %{r}, {8 * k}(%r10)" for k, r in enumerate(SAVED)], "popq 48(%r10)",
    *[f"movabsq ${v}, %{r}" for r, v in VALUES.items()],
    "call *target(%rip)",
    *[line for r, v in VALUES.items() for line in (f"movabsq ${v}, %r11", f"cmpq %r11, %{r}", "jne 2f")],
    "movq top(%rip), %r10", "subq $56, %r10", "movq %r10, top(%rip)", *[f"movq {8 * k}(%r10), %{r}" for k, r in enumerate(SAVED)],
    *[f"movabsq $0x5a5a5a5a5a5a5a5a, %{r}" for r in SPOILED], *[f"movq %r8, %xmm{k}" for k in range(2, 16)],
    "pushq 48(%r10)", "movq %r8, %r10", "movq %r8, %r11", "ret", "2: andq $-16, %rsp", "call changed", "ud2",
]


def page(name):
    return f"_{name}@PAGE" if APPLE else name


def rest_of(name):
    return f"_{name}@PAGEOFF" if APPLE else f":lo12:{name}"


def global_on_arm(op, register, name, through="x16"):
    return [f"adrp {through}, {page(name)}", f"{op} {register}, [{through}, {rest_of(name)}]"]


def pairs_on_arm(op, base):
    names = [f"x{k}" for k in range(19, 31)] + [f"d{k}" for k in range(8, 16)]
    return [f"{op} {names[k]}, {names[k + 1]}, [{base}, #{8 * k}]" for k in range(0, 20, 2)]


def number_on_arm(register, k):
    return [f"mov {register}, #{0x1111 * (k - 18) + k}", f"movk {register}, #{0x2222 + k}, lsl #32"]


CALLED = "_" if APPLE else ""
ON_ARM = [
    "mov x16, sp", "tst x16, #15", "b.eq 1f", "and x16, x16, #-16", "mov sp, x16", f"bl {CALLED}askew", "brk #1", "1:",
    *global_on_arm("ldr", "x17", "top"), "add x10, x17, #160", *global_on_arm("str", "x10", "top"), *pairs_on_arm("stp", "x17"),
    *[line for k in range(19, 30) for line in number_on_arm(f"x{k}", k)], *[f"fmov d{k}, x{k + 11}" for k in range(8, 16)],
    *global_on_arm("ldr", "x9", "target"), "blr x9",
    *[line for k in range(19, 30) for line in (*number_on_arm("x9", k), f"cmp x{k}, x9", "b.ne 2f")], *[line for k in range(8, 16) for line in (f"fmov x9, d{k}", f"cmp x9, x{k + 11}", "b.ne 2f")],
    *global_on_arm("ldr", "x17", "top"), "sub x17, x17, #160", *global_on_arm("str", "x17", "top"), *pairs_on_arm("ldp", "x17"),
    "mov x9, #0x5a5a", "movk x9, #0x5a5a, lsl #32", *[f"mov x{k}, x9" for k in [*range(2, 9), *range(10, 18)]], *[f"dup v{k}.2d, x9" for k in [*range(4, 8), *range(16, 32)]],
    "ret", f"2: bl {CALLED}changed", "brk #1",
]
SAVED_ON_RISCV = [f"s{k}" for k in range(12)]
KEPT_ON_RISCV = 8 * 25


def number_on_riscv(k):
    return 0x11111111 * (k % 6 + 1) + 0x1234 + k


ON_RISCV = [
    "andi t5, sp, 15", "beqz t5, 1f", "andi sp, sp, -16", "call askew", "unimp", "1:",
    "lla t5, top", "ld t6, 0(t5)", f"addi t4, t6, {KEPT_ON_RISCV}", "sd t4, 0(t5)",
    *[f"sd {r}, {8 * k}(t6)" for k, r in enumerate(SAVED_ON_RISCV)], *[f"fsd f{r}, {8 * k + 96}(t6)" for k, r in enumerate(SAVED_ON_RISCV)], "sd ra, 192(t6)",
    *[f"li {r}, {number_on_riscv(k)}" for k, r in enumerate(SAVED_ON_RISCV)], *[f"fmv.d.x f{r}, {r}" for r in SAVED_ON_RISCV],
    "lla t5, target", "ld t5, 0(t5)", "jalr t5",
    *[line for k, r in enumerate(SAVED_ON_RISCV) for line in (f"li t4, {number_on_riscv(k)}", f"bne {r}, t4, 2f", f"fmv.x.d t5, f{r}", "bne t5, t4, 2f")],
    "lla t5, top", "ld t6, 0(t5)", f"addi t6, t6, -{KEPT_ON_RISCV}", "sd t6, 0(t5)",
    *[f"ld {r}, {8 * k}(t6)" for k, r in enumerate(SAVED_ON_RISCV)], *[f"fld f{r}, {8 * k + 96}(t6)" for k, r in enumerate(SAVED_ON_RISCV)], "ld ra, 192(t6)",
    "li t6, 0x5a5a5a5a5a5a5a5a", *[f"mv {r}, t6" for r in ["a2", "a3", "a4", "a5", "a6", "a7", "t0", "t1", "t2", "t3", "t4", "t5"]],
    *[f"fmv.d.x {r}, t6" for r in [f"fa{k}" for k in range(2, 8)] + [f"ft{k}" for k in range(12)]],
    "ret", "2: call changed", "unimp",
]
if RISCV:
    ENTRY = ".globl f{i}\\n.type f{i},@function\\nf{i}: lla t5, real_f{i}\\n lla t6, target\\n sd t5, 0(t6)\\n tail probing\\n"
    PROBE = PROBE.replace("shadow[7 * 1000]", "shadow[25 * 1000]")
if ARM:
    ENTRY = f".globl {CALLED}f{{i}}\\n.p2align 2\\n{CALLED}f{{i}}: adrp x16, {page('real_f{i}')}\\n add x16, x16, {rest_of('real_f{i}')}\\n adrp x17, {page('target')}\\n str x16, [x17, {rest_of('target')}]\\n b probing\\n"
    PROBE = PROBE.replace(".globl probe\\n.type probe,@function\\nprobe:", f".globl {CALLED}probe\\n.p2align 2\\n{CALLED}probe:").replace("shadow[7 * 1000]", "shadow[20 * 1000]")
PROBE += "".join(f'"{line}\\n"\n' for line in (ON_ARM if ARM else ON_RISCV if RISCV else ON_X86)) + ");\n"
DREAM_HEAD = """@trusted

use std.c.{CStr, Foreign}

fn address(p: ptr<u8>?) -> usize {
    match p {
        Some(p) => p.address()
        None => 0
    }
}

fn same_text(a: CStr, b: str) -> bool { a.as_bytes() == b.bytes() }

"""
DREAM_MAIN = """fn main()
    needs Out, Foreign, Io, Alloc
{
    all()
    Io.map([1, 2, 3], 3, |_| {
        all()
        Io.yield()?
        all()
    }) else { panic("stopped") }
    if failures() == 0 { Out.println("fine") } else { panic("wrong") }
}
"""


HEAD_ON_WINDOWS = HEAD.replace("#include <pthread.h>\n", "#include <immintrin.h>\n")
SAVED_ON_WINDOWS = ["rbx", "rbp", "rdi", "rsi", "r12", "r13", "r14", "r15"]
VALUES_ON_WINDOWS = {r: 0x1111111111111111 * (k + 3) + k for k, r in enumerate(SAVED_ON_WINDOWS)}
VECTORS_ON_WINDOWS = {k: 0x0101010101010101 * k + 0x40 for k in range(6, 16)}
KEPT_ON_WINDOWS = 8 * len(SAVED_ON_WINDOWS) + 8 + 16 * len(VECTORS_ON_WINDOWS)
PROBE_ON_WINDOWS = """
static int failed;
void wrong(int which, int at, int test) {
    if (failed++ < 20) printf("wrong: signature %d, place %d, test %d\\n", which, at, test);
    fflush(stdout);
}
int failures(void) { return failed; }
void *pointer(size_t address) { return (void *)address; }
void probe(void);
extern void *target;
static uint64_t shadow[""" + str(KEPT_ON_WINDOWS // 8) + """ * 1000];
uint64_t *top = shadow;
void aim(void *at) { target = at; }
void changed(void) { wrong(-1, 0, 0); }
void askew(void) { wrong(-2, 0, 0); }
"""


def assembled_on_windows():
    ends = [8 * k for k in range(len(SAVED_ON_WINDOWS))]
    at_return = 8 * len(SAVED_ON_WINDOWS)
    vectors = {k: at_return + 8 + 16 * i for i, k in enumerate(VECTORS_ON_WINDOWS)}
    lines = ["lea r11, [rsp + 8]", "test r11, 15", "jz aligned", "and rsp, -16", "sub rsp, 32", "call askew", "ud2", "aligned:"]
    lines += ["ADDRESS r11, top", "mov r10, [r11]", f"add qword ptr [r11], {KEPT_ON_WINDOWS}"]
    lines += [f"mov [r10 + {o}], {r}" for o, r in zip(ends, SAVED_ON_WINDOWS)] + [f"movups xmmword ptr [r10 + {o}], xmm{k}" for k, o in vectors.items()]
    lines += [f"pop qword ptr [r10 + {at_return}]"]
    for k, v in VECTORS_ON_WINDOWS.items():
        lines += [f"CONSTANT r11, {v}", f"MOVE xmm{k}, r11", f"punpcklqdq xmm{k}, xmm{k}"]
    lines += [f"CONSTANT {r}, {v}" for r, v in VALUES_ON_WINDOWS.items()]
    lines += ["ADDRESS r11, target", "call qword ptr [r11]"]
    for r, v in VALUES_ON_WINDOWS.items():
        lines += [f"CONSTANT r11, {v}", f"cmp {r}, r11", "jne spoiled"]
    for k, v in VECTORS_ON_WINDOWS.items():
        lines += [f"CONSTANT r11, {v}", f"MOVE r10, xmm{k}", "cmp r10, r11", "jne spoiled", f"movhlps xmm5, xmm{k}", "MOVE r10, xmm5", "cmp r10, r11", "jne spoiled"]
    lines += ["ADDRESS r11, top", f"sub qword ptr [r11], {KEPT_ON_WINDOWS}", "mov r10, [r11]"]
    lines += [f"mov {r}, [r10 + {o}]" for o, r in zip(ends, SAVED_ON_WINDOWS)] + [f"movups xmm{k}, xmmword ptr [r10 + {o}]" for k, o in vectors.items()]
    lines += [f"CONSTANT {r}, {0x5A5A5A5A5A5A5A5A}" for r in ["rcx", "rdx", "r8", "r9"]] + [f"MOVE xmm{k}, r8" for k in range(1, 6)]
    lines += [f"push qword ptr [r10 + {at_return}]", "mov r10, r8", "mov r11, r8", "ret", "spoiled:", "and rsp, -16", "sub rsp, 32", "call changed", "ud2"]
    entries = [line for i in range(SIGNATURES) for line in (f"f{i}:", f"ADDRESS r10, real_f{i}", "jmp onward")]
    onward = ["onward:", "ADDRESS r11, target", "mov [r11], r10", "jmp probe"]
    names = {"ADDRESS": "mov" if WITH_CL else "movabs", "CONSTANT": "mov" if WITH_CL else "movabs", "MOVE": "movd" if WITH_CL else "movq"}
    out = []
    for line in ["probe:"] + lines + entries + onward:
        word, _, rest = line.partition(" ")
        if word == "ADDRESS":
            register, _, name = rest.partition(", ")
            rest = f"{register}, offset {name}"
        if WITH_CL and line.endswith(":"):
            line += ":"
        out.append(f"{names[word]} {rest}" if word in names else line)
    exported = ["probe"] + [f"f{i}" for i in range(SIGNATURES)]
    needed = ["top", "changed", "askew"] + [f"real_f{i}" for i in range(SIGNATURES)]
    if WITH_CL:
        head = [f"public {n}" for n in exported + ["target"]] + [f"extern {n}:{'qword' if n == 'top' else 'proc'}" for n in needed]
        return "\n".join(head + [".data", "target dq 0", ".code"] + out + ["end"]) + "\n"
    head = [".intel_syntax noprefix"] + [f".globl {n}" for n in exported + ["target"]] + [".data", ".balign 8", "target: .quad 0", ".text"]
    return "\n".join(head + out) + "\n"


def exported_on_windows(b):
    names = ["wrong", "failures", "pointer", "aim", "probe"] + [f"{k}{i}" for i in range(SIGNATURES) for k in ["f"] + ["drive"] * (not b.library)]
    return "LIBRARY fuzzed\nEXPORTS\n" + "".join(f"    {n}\n" for n in names)


def steps_on_windows(b, folder):
    (folder / "probe.asm").write_text(assembled_on_windows())
    (folder / "probe.s").write_text(assembled_on_windows())
    (folder / "fuzzed.def").write_text(exported_on_windows(b))
    made = [DREAM, "build", "made.dream", "--accept-assume", "--no-cache", "--target=x86_64-windows", "--library-path=.", "-o", "made.dll" if b.library else "run.exe"] + [SMALLER] * b.optimized + ["--cpu=x86-64-v3"] * b.wide
    if WITH_CL:
        level = "/Od" if b.c_level == "-O0" else "/O2"
        made_by_c = [["ml64", "/nologo", "/c", "probe.asm"], ["cl", "/nologo", "/w", "/std:c11", level, "/LD", *["/arch:AVX2"] * b.wide, "fuzzed.c", "probe.obj", "/link", "/DEF:fuzzed.def"]]
    else:
        made_by_c = [[*b.compiler.split(), "-w", b.c_level, "-Wno-psabi", *["-mavx2"] * b.wide, "-shared", "fuzzed.c", "probe.s", "fuzzed.def", "-o", "fuzzed.dll"]]
    by_main = [[*b.r.choice(COMPILERS).split(), "-w", b.c_level, "-Wno-psabi", *["-mavx2"] * b.wide, "main.c", "made.lib", "fuzzed.dll", "-pthread", "-static", "-o", "run.exe"]] * b.library
    return [*made_by_c, made, *by_main, [str(folder / "run.exe")] if ON_WINDOWS else ["wine", "run.exe"]]


def attempt(folder, command, limit=120):
    try:
        done = subprocess.run(command, capture_output=True, text=True, timeout=limit, cwd=folder)
    except subprocess.TimeoutExpired:
        return f"never ends: {' '.join(map(str, command))}"
    return None if done.returncode == 0 else f"{' '.join(map(str, command))} -> {done.returncode}\n{done.stdout[-1500:]}{done.stderr[-2500:]}"


def judge(seed):
    b = Batch(seed)
    folder = KEEP / str(seed)
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir(parents=True)
    c, dream, main = b.written()
    (folder / "fuzzed.c").write_text(c)
    (folder / "made.dream").write_text(dream)
    flags = ["-w", b.c_level, "-Wno-psabi"] + ["-mavx2"] * (b.wide and X86)
    made = [DREAM, "build", "made.dream", "--accept-assume", "--no-cache", "--library-path=.", f"--rpath={HERE}", *FOR_OTHER] + [SMALLER] * (b.optimized and not os.environ.get("DREAM_FUZZ_DEBUG")) + ["--cpu=x86-64-v3"] * (b.wide and X86)
    if b.library:
        (folder / "main.c").write_text(main)
    steps = [[*b.compiler.split(), *flags, "-shared", "-fPIC", "fuzzed.c", "-o", f"libfuzzed.{SHARED}"]]
    if WINDOWS:
        steps = steps_on_windows(b, folder)
    elif b.library:
        static = b.r.random() < 0.5
        name = "libmade.a" if static else f"libmade.{SHARED}"
        steps += [[*made, "-o", name], [*b.r.choice(COMPILERS).split(), *flags, "main.c", name, f"libfuzzed.{SHARED}", f"-Wl,-rpath,{HERE}", "-pthread", "-o", "run"]]
    else:
        steps += [[*made, "-o", "run"]]
    if not WINDOWS:
        steps += [[*EMULATOR, "./run"]]
    for s in steps:
        failed = attempt(folder, s)
        if failed:
            return seed, failed
    shutil.rmtree(folder, ignore_errors=True)
    return seed, None


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: foreign.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        bad = [x for x in pool.map(judge, range(first, first + count)) if x[1]]
    print(f"{count} programs, {2 * SIGNATURES * count} signatures: {len(bad)} failed")
    for seed, said in bad[:8]:
        print(f"{KEEP / str(seed)}: {said[:1500]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
