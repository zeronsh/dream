import collections, concurrent.futures, os, pathlib, random, shutil, subprocess, sys, tempfile, zlib
os.environ.setdefault("DREAM_VERIFY", "1")

HERE = pathlib.Path(__file__).resolve().parent
DREAM = os.environ.get("DREAM_FOR_WASM") or str(HERE.parents[1] / "target/fastrel/dream")
JUDGE = os.environ.get("DREAMFUZZ_FOR_WASM") or str(HERE.parents[1] / "target/fastrel/dreamfuzz")
WASMTIME = os.environ.get("DREAM_WASMTIME")
COUNTED = os.environ.get("ON_WASM_COUNTED")
WORDS_MAY_SHOW = os.environ.get("ON_WASM_WORDS_MAY_SHOW")
NARROW = os.environ.get("DREAMFUZZ_NARROW")
REASONS = {"Bounds": "index out of bounds", "Overflow": "integer overflow", "DivZero": "division by zero", "Assert": "assertion failed", "Shift": "shift amount out of range", "Cast": "value does not fit the target type", "Expect": "expected a value", "Unreachable": "entered unreachable code"}
TARGET = "--target=wasm32-wasi"
ENGINES = ["node", "wasmtime"] if WASMTIME else ["node"]
WAYS = {"debug": ("--debug", []), "fast": ("--release", []), "small": ("--release", ["--small"])}
LEVELS = [[], [], [], ["--cpu=wasm-relaxed"]]
BATCH = 100
MEMORY_SECTION = 5
PAGES_BELOW_THE_HEAP = [32768, 32764, 32767, 64500]
RAISED = 0.35
USAGE = """on_wasm.py valid FIRST_SEED COUNT [JOBS]
on_wasm.py files FILES
on_wasm.py stand_ins FOLDER"""


def command(engine, module, args=()):
    if engine == "wasmtime":
        return [WASMTIME, "run", "-C", "cache=n", "-W", "max-wasm-stack=4000000,relaxed-simd=y", module, *args]
    return ["node", "--stack-size=3900", "--no-warnings", str(HERE / "wasi.mjs"), module, *args]


def counted(what):
    if COUNTED:
        with open(COUNTED, "a") as f:
            f.write(what + "\n")


def finished(command, limit=100):
    try:
        x = subprocess.run(command, capture_output=True, stdin=subprocess.DEVNULL, timeout=limit)
    except subprocess.TimeoutExpired:
        return "no end", "", ""
    said = x.stderr.decode(errors="replace")
    head = next((l for l in said.split("\n") if l.strip()), "") if x.returncode else ""
    return 101 if head.startswith("panic: ") else x.returncode, x.stdout.decode(errors="replace"), head


def number(bytes, at):
    n = shift = 0
    while True:
        b = bytes[at]
        n, shift, at = n | (b & 127) << shift, shift + 7, at + 1
        if b < 128:
            return n, at


def spelled(n):
    out = bytearray()
    while n > 127:
        out.append(n & 127 | 128)
        n >>= 7
    return bytes(out + bytes([n]))


def raise_heap(module):
    old = pathlib.Path(module).read_bytes()
    pages = PAGES_BELOW_THE_HEAP[zlib.crc32(old) % len(PAGES_BELOW_THE_HEAP)]
    out, at = [old[:8]], 8
    while at < len(old):
        kind = old[at]
        size, start = number(old, at + 1)
        body, at = old[start : start + size], start + size
        if kind == MEMORY_SECTION and body[:2] == b"\x01\x00":
            body = body[:2] + spelled(max(number(body, 2)[0], pages))
        out += [bytes([kind]), spelled(len(body)), body]
    pathlib.Path(module).write_bytes(b"".join(out))


def build(source, out, flags):
    return subprocess.run([DREAM, "build", "-j", "1", "--no-cache", "--accept-assume", *flags, "-o", out, source], capture_output=True, text=True, timeout=300)


def told(a, b):
    if a[1] != b[1]:
        x, y = a[1].split("\n"), b[1].split("\n")
        at = next((i for i, (p, q) in enumerate(zip(x, y)) if p != q), min(len(x), len(y)))
        return f"line {at + 1}: {(x + [''])[at][:200]!r} | {(y + [''])[at][:200]!r}; {a[0]} {a[2][:200]} | {b[0]} {b[2][:200]}"
    return f"{a[0]} {a[2][:300]} | {b[0]} {b[2][:300]}"


def compared(source, wanted=None):
    with tempfile.TemporaryDirectory(prefix="on-wasm-") as folder:
        seen, plain = {}, {}
        for way, (mode, more) in WAYS.items():
            if way != "small" and not wanted and not NARROW:
                b = build(source, f"{folder}/plain", [mode])
                if b.returncode:
                    return f"rejected, natively {mode}: {b.stderr[:300]}"
                plain[way] = finished([f"{folder}/plain"])
            level = random.Random(f"{source}{way}").choice(LEVELS) if way != "debug" else []
            b = build(source, f"{folder}/{way}.wasm", [mode, TARGET, *more, *level])
            if b.returncode:
                kind = "rejected" if "error" in b.stderr and "E0999" not in b.stderr and "panicked" not in b.stderr else "failed"
                return f"{kind}, wasm {way}: {b.stderr[:400]}"
            raised = random.Random(f"{way}{source}").random() < RAISED
            if raised:
                raise_heap(f"{folder}/{way}.wasm")
            for engine in ENGINES:
                code, out, head = finished(command(engine, f"{folder}/{way}.wasm"))
                seen[way, engine] = code, out, head.replace(str(source), pathlib.Path(source).name)
                counted(f"{way} {engine}{' raised' * raised}")
        first = seen["fast", "node"]
        for (way, engine), got in seen.items():
            if got[:2] != first[:2]:
                return f"failed, wasm differs from itself: fast node | {way} {engine}: {told(first, got)}"
            native = wanted or (NARROW or WORDS_MAY_SHOW) and first or plain["debug" if way == "debug" else "fast"]
            if got[:2] != native[:2] or not (got[2].startswith(wanted[2]) if wanted else got[2] == native[2]):
                return f"failed, {'reference' if wanted else 'native'} | {way} {engine}: {told(native, got)}"
        reason = next((name for name, why in REASONS.items() if first[0] == 101 and first[2].startswith(f"panic: {why}")), None)
        return f"agreed, Trap({reason})" if reason else f"agreed, Exit({first[0]})"


def judge(files):
    if NARROW:
        said = [compared(f) for f in files]
        for f, x in zip(files, said):
            print(f"{f}: " + x.replace("\n", " "), flush=True)
        sys.exit(not all(x.startswith("agreed") for x in said))
    sound = True
    asked = subprocess.run([JUDGE, *files], capture_output=True, text=True)
    lines = asked.stdout.splitlines()
    for k, line in enumerate(lines):
        path, _, said = line.partition(": ")
        if said.startswith("agreed") and path in files:
            found = compared(path)
            if not found.startswith("agreed"):
                line = f"{path}: failed, {found}".replace("\n", " ")
                sound = False
        print(line, flush=True)
    sys.stderr.write(asked.stderr)
    sys.exit(asked.returncode or not sound)


def compiler(args):
    if "--interp" in args or args[:1] not in (["run"], ["build"]):
        os.execv(DREAM, [DREAM, *args])
    engine = os.environ.get("ON_WASM_ENGINE") or random.choice(ENGINES)
    release = any(a in args for a in ["-O", "--release"])
    small = ["--small"] * (release and random.random() < 0.3)
    cpu = random.choice(LEVELS) if release else []
    raised = random.random() < RAISED
    way = "small" if small else "fast" if release else "debug"
    if args[0] == "build":
        at = args.index("-o") + 1
        out = os.path.abspath(args[at])
        args[at] = out + ".wasm"
        done = subprocess.run([DREAM, *args, TARGET, *small, *cpu])
        if done.returncode == 0:
            if raised:
                raise_heap(out + ".wasm")
            pathlib.Path(out).write_text("#!/bin/sh\nexec " + " ".join(f"'{c}'" for c in command(engine, out + ".wasm")) + ' "$@"\n')
            os.chmod(out, 0o755)
            counted(f"{way} {engine}{' raised' * raised}")
        sys.exit(done.returncode)
    if "-o" in args:
        at = args.index("-o")
        del args[at : at + 2]
    with tempfile.TemporaryDirectory(prefix="on-wasm-") as folder:
        done = subprocess.run([DREAM, "build", *args[1:], TARGET, *small, *cpu, "-o", f"{folder}/x.wasm"])
        if done.returncode:
            sys.exit(done.returncode)
        if raised:
            raise_heap(f"{folder}/x.wasm")
        counted(f"{way} {engine}{' raised' * raised}")
        ran = subprocess.run(command(engine, f"{folder}/x.wasm"), stderr=subprocess.PIPE, text=True, errors="replace")
        sys.stderr.write(ran.stderr)
        if ran.returncode:
            sys.stderr.write(f"\non {engine}, {way} {cpu}\n")
        panicked = any(l.startswith("panic: ") for l in ran.stderr.splitlines())
        sys.exit(101 if panicked else ran.returncode)


def one(source):
    code, _, said = source.with_suffix(".end").read_text().partition(" ")
    wanted = (int(code), source.with_suffix(".output").read_text(errors="replace"), said if code != "0" else "")
    try:
        said = compared(str(source), wanted)
    except subprocess.TimeoutExpired as e:
        said = f"failed, {e}"
    if not said.startswith("failed"):
        for kind in [".dream", ".output", ".end"]:
            source.with_suffix(kind).unlink()
    return source, said


def valid(first, count, jobs):
    keep = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="on-wasm-valid-"))
    keep.mkdir(parents=True, exist_ok=True)
    kinds, programs = collections.Counter(), 0
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for at in range(first, first + count, BATCH):
            made = min(BATCH, first + count - at)
            subprocess.run([JUDGE, "write", str(keep), str(at), str(made)], check=True, env={**os.environ, "DREAMFUZZ_NARROW": "1"})
            for source, said in pool.map(one, [p for p in (keep / f"{s}.dream" for s in range(at, at + made)) if p.exists()]):
                programs += 1
                kinds[said if said.startswith("agreed") else said.split(",")[0]] += 1
                if not said.startswith("agreed"):
                    print(f"{source}: {said}", flush=True)
            print(f"{programs} programs: {dict(kinds)}", flush=True)
    sys.exit(bool(kinds["failed"]))


def main():
    args = sys.argv[1:]
    if args[:2] == ["as", "dream"]:
        compiler(args[2:])
    if args[:2] == ["as", "dreamfuzz"]:
        judge(args[2:])
    if args[:1] == ["valid"] and len(args) > 2:
        valid(int(args[1]), int(args[2]), int(args[3]) if len(args) > 3 else os.cpu_count())
    if args[:1] == ["files"]:
        for f in args[1:]:
            print(f"{f}: {compared(f)}", flush=True)
        return
    if args[:1] == ["stand_ins"] and len(args) == 2:
        for name in ["dream", "dreamfuzz"]:
            at = pathlib.Path(args[1]) / name
            at.unlink(missing_ok=True)
            at.write_text(f"#!/bin/sh\nexec {sys.executable} '{pathlib.Path(__file__).resolve()}' as {name} \"$@\"\n")
            at.chmod(0o755)
        return
    sys.exit(USAGE)


if __name__ == "__main__":
    main()
