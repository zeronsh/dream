import concurrent.futures
import os
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM") or str(pathlib.Path(__file__).resolve().parents[2] / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-joined-words-"))
WIDTHS = [8, 16, 32, 64]
FUNCTIONS = 80
WAYS = [(["-O"], []), (["--small"], [])] + [(["-O", "--target=aarch64-linux"], ["qemu-aarch64"])] * bool(shutil.which("qemu-aarch64"))


class Words:
    def __init__(self, r):
        self.r = r
        self.given = []
        for i in range(4):
            width = r.choice(WIDTHS)
            self.given.append((f"p{i}", width, r.choice([r.getrandbits(width), (1 << width) - 1, r.getrandbits(width)])))

    def by(self, width):
        whole = list(range(8, width, 8)) * 4
        return self.r.choice([*whole, self.r.randrange(1, width)])

    def cast(self, text, width, to):
        return text if width == to else f"({text} as u{to})"

    def mask(self, width):
        ones = (1 << self.r.choice([4, 8, 12, 16, 32])) - 1
        return self.r.choice([ones, ones << self.r.randrange(0, 40, 8), ~ones, self.r.getrandbits(width)]) & (1 << width) - 1

    def joined(self, width, depth):
        low = self.r.choice([w for w in WIDTHS if w <= width])
        (a, x), (b, y) = self.word(low, depth - 1), self.word(width, depth - 1)
        by = self.r.choice([low % width, low % width, self.by(width)])
        sides = [self.cast(a, low, width), f"({b} << {by})" if by else b]
        self.r.shuffle(sides)
        return f"({sides[0]} | {sides[1]})", x | y << by & (1 << width) - 1

    def word(self, width, depth):
        k, full = self.r.random(), (1 << width) - 1
        if depth == 0 or k < 0.08:
            name, own, value = self.r.choice(self.given)
            return self.cast(name, own, width), value & full
        if k < 0.42:
            return self.joined(width, depth)
        if k < 0.78:
            text, value = self.word(width, depth - 1)
            by, mask = self.by(width), self.mask(width)
            return (f"({text} >> {by})", value >> by) if k < 0.56 else (f"({text} << {by})", value << by & full) if k < 0.66 else (f"({text} & {mask}u{width})", value & mask)
        own = self.r.choice(WIDTHS)
        text, value = self.word(own, depth - 1)
        return self.cast(text, own, width), value & full


def program(seed):
    r, functions, calls, expected = random.Random(seed), [], [], []
    for i in range(FUNCTIONS):
        words = Words(r)
        width, by = r.choice([8, 16, 32, 32]), r.choice([0, 0, 8, 16, 32])
        text, value = words.joined(64, r.randrange(2, 6)) if r.random() < 0.5 else words.word(64, r.randrange(2, 6))
        params = ", ".join(f"{name}: u{own}" for name, own, _ in words.given)
        functions.append(f"@noinline\nfn f{i}({params}) -> u{width} {{ (({text} >> {by}) as u{width}) }}\n")
        calls.append(f'    Out.println("{{f{i}({", ".join(f"{v}u{own}" for _, own, v in words.given)})}}")\n')
        expected.append(str(value >> by & (1 << width) - 1))
    return "".join(functions) + "fn main()\n    needs Alloc, Out\n{\n" + "".join(calls) + "}\n", expected


def one(seed):
    source, made = KEEP / f"{seed}.dream", KEEP / f"{seed}.out"
    text, expected = program(seed)
    source.write_text(text)
    wrong = []
    for mode, runner in WAYS:
        built = subprocess.run([DREAM, "build", "--no-cache", "-j1", *mode, source, "-o", made], capture_output=True, text=True, errors="replace", timeout=200)
        if built.returncode:
            wrong.append(f"{' '.join(mode)}: does not build: {built.stderr[:900]}")
            continue
        said = subprocess.run([*runner, made], capture_output=True, text=True, errors="replace", timeout=100).stdout.split()
        if said != expected:
            first = next((i for i, (x, y) in enumerate(zip(said, expected)) if x != y), min(len(said), FUNCTIONS - 1))
            wrong.append(f"{' '.join(mode)}: f{first} gives {said[first:first + 1]} and not {expected[first]}")
    made.unlink(missing_ok=True)
    if not wrong:
        source.unlink()
    return seed, wrong


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: joined_words.py FIRST_SEED COUNT")
    first, count = int(sys.argv[1]), int(sys.argv[2])
    KEEP.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("DREAM_FUZZ_JOBS") or os.cpu_count())) as pool:
        wrong = [x for x in pool.map(one, range(first, first + count)) if x[1]]
    print(f"{count - len(wrong)} right, {len(wrong)} wrong, {FUNCTIONS} functions in each")
    for seed, said in wrong[:20]:
        print(f"{KEEP / f'{seed}.dream'}: " + "\n".join(said))
    sys.exit(bool(wrong))


main()
