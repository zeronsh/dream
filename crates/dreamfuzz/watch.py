import os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../target/fastrel/dream")
KEEP = os.environ.get("DREAM_FUZZ_KEEP")
ROOM = None
WHOLE = {"u8": 1, "u16": 2, "u32": 4, "u64": 8}
RECORDS = {"Wide": (("a", "u64"), ("b", "u32"), ("c", "u32")), "Near": (("a", "u32"), ("b", "u16"), ("c", "u16")), "Long": (("a", "u64"), ("b", "u64"), ("c", "u64")), "Odd": (("a", "u32"), ("b", "u32"), ("c", "u32"))}
HEAD = """@trusted

use std.intrinsics.{ptr_copy, ptr_move, ptr_set}

struct Wide { a: u64, b: u32, c: u32 }
struct Near { a: u32, b: u16, c: u16 }
struct Long { a: u64, b: u64, c: u64 }
struct Odd { a: u32, b: u32, c: u32 }

"""


class Stops(Exception):
    pass


class Block:
    def __init__(self, name, size, align):
        self.name, self.align, self.freed = name, align, False
        self.bytes = [ROOM] * size


def parts(kind):
    at, found = 0, []
    for name, part in RECORDS.get(kind, ((None, kind),)):
        found.append((name, part, at))
        at += WHOLE[part]
    return found, at, max(WHOLE[p[1]] for p in found)


class Maker:
    def __init__(self, seed):
        self.rng, self.lines, self.blocks, self.sum = random.Random(seed), [], [], 0
        self.big = self.rng.random() < 0.3

    def put(self, line):
        self.lines.append("    " + line)

    def stop(self, what, n, why):
        raise Stops(f"{what} {n} bytes {why}")

    def reach(self, b, off):
        if off > 0:
            if b.freed:
                self.stop("going over", off, "that were freed")
            if off > len(b.bytes):
                self.stop("going over", off, "past the end of their object")

    def look(self, what, b, off, n):
        for k in range(off, off + n):
            if b.freed:
                self.stop(what, n, "that were freed")
            if k >= len(b.bytes):
                self.stop(what, n, "past the end of their object")
            if what == "reading" and b.bytes[k] is ROOM:
                self.stop(what, n, "that nothing was written to")

    def place(self, b, off, kind=None):
        text = b.name if off == 0 and self.rng.random() < 0.5 else f"{b.name}.add({off})"
        return text + (f".cast<{kind}>()" if kind else "")

    def store(self, b, off, kind):
        fields, size, _ = parts(kind)
        values = [self.rng.choice([0, 1, self.rng.randrange(256 ** WHOLE[p]), 256 ** WHOLE[p] - 1]) for _, p, _ in fields]
        text = str(values[0]) if kind in WHOLE else f"{kind} {{ " + ", ".join(f"{f[0]}: {v}" for f, v in zip(fields, values)) + " }"
        self.put(f"{self.place(b, off, kind)}.store({text})")
        self.reach(b, off)
        self.look("writing", b, off, size)
        for (_, part, at), v in zip(fields, values):
            b.bytes[off + at:off + at + WHOLE[part]] = v.to_bytes(WHOLE[part], "little")

    def load(self, b, off, kind):
        fields, size, _ = parts(kind)
        self.put(f"let x{len(self.lines)} = {self.place(b, off, kind)}.load()")
        name = f"x{len(self.lines) - 1}"
        self.put("sum = sum *% 31 +% " + (f"{name} as u64" if kind in WHOLE else " +% ".join(f"{name}.{f[0]} as u64" for f in fields)))
        self.reach(b, off)
        self.look("reading", b, off, size)
        here = sum(int.from_bytes(bytes(b.bytes[off + at:off + at + WHOLE[p]]), "little") for _, p, at in fields)
        self.sum = (self.sum * 31 + here) % 2**64

    def set(self, b, off, n):
        v = self.rng.randrange(256)
        self.put(f"ptr_set({self.place(b, off)}, {v}, {n})")
        self.reach(b, off)
        self.look("writing", b, off, n)
        b.bytes[off:off + n] = [v] * n

    def copy(self, a, to, b, off, n):
        self.put(f"{'ptr_move' if a is b else 'ptr_copy'}({self.place(a, to)}, {self.place(b, off)}, {n})")
        self.reach(a, to)
        self.reach(b, off)
        self.look("reading", b, off, n)
        self.look("writing", a, to, n)
        a.bytes[to:to + n] = b.bytes[off:off + n]

    def turns(self, b, off, kind, n):
        size = WHOLE[kind]
        self.put(f"for i in 0..{n}usize {{ sum = sum *% 31 +% {b.name}.add({off} + i * {size}).cast<{kind}>().load() as u64 }}")
        for i in range(n):
            self.reach(b, off + i * size)
            self.look("reading", b, off + i * size, size)
            self.sum = (self.sum * 31 + int.from_bytes(bytes(b.bytes[off + i * size:off + i * size + size]), "little")) % 2**64

    def allocate(self):
        rng = self.rng
        size = rng.choice([1, 3, 8, 13, 16, 24, 40, 100, rng.randrange(1, 300), rng.randrange(1, 5000)])
        if self.big and rng.random() < 0.5:
            size = rng.choice([65535, 65536, 65537, 131072, rng.randrange(60000, 300000)])
        b = Block(f"p{len(self.blocks)}", size, rng.choice([1, 2, 4, 8, 16]))
        self.put(f"var {b.name} = Alloc.alloc({size}, {b.align})")
        self.blocks.append(b)

    def written(self, b):
        k = self.rng.randrange(len(b.bytes))
        while k < len(b.bytes) and b.bytes[k] is ROOM:
            k += 1
        end = k
        while end < len(b.bytes) and b.bytes[end] is not ROOM and end - k < 70000:
            end += 1
        return k, end

    def act(self):
        rng = self.rng
        alive = [b for b in self.blocks if not b.freed]
        p = rng.random()
        if not alive or p < 0.12 and len(self.blocks) < 12:
            return self.allocate()
        b = rng.choice(alive)
        kinds = [k for k in list(WHOLE) + list(RECORDS) if parts(k)[2] <= b.align and parts(k)[1] <= len(b.bytes)]
        kind = rng.choice(kinds)
        _, size, align = parts(kind)
        if p < 0.4:
            return self.store(b, self.near(b, size, align), kind)
        if p < 0.52:
            off = rng.randrange(len(b.bytes))
            return self.set(b, off, rng.randint(0, len(b.bytes) - off))
        k, end = self.written(b)
        if p < 0.72:
            off = -(-k // align) * align
            if off + size <= end:
                self.load(b, off, kind)
        elif p < 0.8:
            kind = rng.choice([k for k in WHOLE if WHOLE[k] <= b.align])
            off = -(-k // WHOLE[kind]) * WHOLE[kind]
            if off < end:
                self.turns(b, off, kind, min(40, (end - off) // WHOLE[kind]))
        elif p < 0.9:
            a = rng.choice(alive)
            n = rng.randint(0, min(end - k, len(a.bytes)))
            if n:
                self.copy(a, rng.randint(0, len(a.bytes) - n), b, k, n)
        elif p < 0.95:
            self.free(b)
        else:
            self.grow(b)

    def near(self, b, size, align):
        rng, most = self.rng, (len(b.bytes) - size) // align
        k = rng.choice([0, most, rng.randint(0, most), rng.randint(0, most)])
        if most * align > 65536 and rng.random() < 0.5:
            k = min(most, max(0, (rng.randrange(1, len(b.bytes) // 65536 + 1) * 65536 - rng.randrange(0, 64)) // align))
        return k * align

    def free(self, b, size=None):
        n = len(b.bytes) if size is None else size
        self.put(f"Alloc.free({b.name}, {n}, {b.align})")
        if b.freed:
            self.stop("freeing", n, "a second time")
        if n != len(b.bytes):
            self.stop("freeing", n, "that are not what was allocated")
        b.freed = True

    def grow(self, b):
        old, new = len(b.bytes), len(b.bytes) + self.rng.choice([1, 8, 100, 5000])
        self.put(f"{b.name} = Alloc.grow({b.name}, {old}, {new}, {b.align})")
        b.bytes += [ROOM] * (new - old)

    def fault(self):
        rng = self.rng
        b = rng.choice(self.blocks)
        kinds = [k for k in list(WHOLE) + list(RECORDS) if parts(k)[2] <= b.align]
        kind = rng.choice(kinds)
        _, size, align = parts(kind)
        n, how = len(b.bytes), rng.randrange(7)
        if how == 0:
            return self.load(b, rng.randint(0, n // align) * align, kind)
        if how == 1:
            return self.store(b, max(0, n // align - rng.randrange(2)) * align, kind)
        if how == 2:
            off = rng.choice([n + 1, n + rng.randrange(1, 16)])
            return self.store(b, off, "u8")
        if how == 3:
            return self.free(b, n if b.freed else rng.choice([n + 1, max(1, n - 1), n * 2]))
        if how == 4:
            off = rng.randint(0, n)
            return self.set(b, off, n - off + rng.randint(1, 16))
        if how == 5:
            off = rng.randrange(n)
            whole = Block("q", n + 16, 1)
            self.blocks.append(whole)
            self.put(f"let q = Alloc.alloc({n + 16}, 1)")
            return self.copy(whole, 0, b, off, rng.randint(1, n - off + 8))
        self.free(b)
        self.load(b, rng.choice([0, rng.randrange(n) // align * align]), kind)

    def program(self):
        said = None
        try:
            for _ in range(self.rng.choice([6, 15, 40])):
                self.act()
            if self.rng.random() < 0.7:
                self.fault()
        except Stops as stops:
            said = str(stops)
        text = HEAD + "fn main()\n    needs Out, Alloc\n{\n    var sum = 0u64\n" + "\n".join(self.lines) + '\n    Out.println("{sum}")\n}\n'
        return text, said, "" if said else f"{self.sum}\n"


def judge(seed, folder):
    text, said, out = Maker(seed).program()
    here = os.path.join(folder, str(seed))
    os.makedirs(here)
    with open(os.path.join(here, "main.dream"), "w") as file:
        file.write(text)
    ran = subprocess.run([DREAM, "run", "--accept-assume", "main.dream"], capture_output=True, text=True, cwd=here, timeout=600)
    told = [l[len("panic: "):] for l in ran.stderr.splitlines() if l.startswith("panic: ")]
    fine = ran.stdout == out and (ran.returncode == 0 and not told if said is None else ran.returncode != 0 and any(t == said or t.startswith(said + " at ") for t in told))
    if fine:
        subprocess.run(["rm", "-rf", here])
        return said is not None, None
    if KEEP:
        os.makedirs(KEEP, exist_ok=True)
        with open(os.path.join(KEEP, f"watch{seed}.dream"), "w") as file:
            file.write(text)
    return said is not None, f"seed {seed}: exit {ran.returncode}, wanted {said or out!r}, got {told or ran.stdout!r}\n{ran.stderr[-600:]}"


def main():
    if len(sys.argv) < 3:
        sys.exit("watch.py FIRST COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    wrong = stopped = 0
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as folder, ThreadPoolExecutor(jobs) as pool:
        for stops, said in pool.map(lambda s: judge(s, folder), range(first, first + count)):
            stopped += stops
            if said:
                wrong += 1
                if wrong <= 5:
                    print(said)
    print(f"{count} programs, {stopped} stop at a fault, {wrong} wrong")
    sys.exit(wrong > 0)


if __name__ == "__main__":
    main()
