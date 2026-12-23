import gzip, random, subprocess

from setup import PLACE, SOURCES

DATA = PLACE / "data"
SYLLABLES = "ka lo mi ter ran su vel o den pha ri quo ax ne bur yl".split()


def words(size):
    r, out, had = random.Random(42), [], 0
    while had < size:
        word = "".join(r.choice(SYLLABLES) for _ in range(r.randrange(4) + 1)) + ("\n" if r.randrange(12) == 0 else " ")
        out.append(word)
        had += len(word)
    return "".join(out)


def tree():
    to = DATA / "gcc-16.2.0"
    if not (to / "ready").exists():
        subprocess.run(["tar", "-xf", PLACE / "archives/gcc-16.2.0.tar.xz", "-C", DATA, *(f"gcc-16.2.0/{part}" for part in ("gcc", "libstdc++-v3", "libgo"))], check=True)
        (to / "ready").write_text("1")
    return to


def records():
    path, r = DATA / "records.ndjson", random.Random(5)
    if not path.exists():
        make()
        path.write_text("".join(
            f'{{"id": {i}, "user": {{"name": "{r.choice(SYLLABLES)}{r.randrange(3000)}", "age": {r.randrange(90)}}}, "tags": ["{r.choice(SYLLABLES)}", "{r.choice(SYLLABLES)}"], "price": {r.randrange(100000) / 100}, "ok": {r.choice(["true", "false"])}}}\n' for i in range(300000)))
        (DATA / "table.txt").write_text("".join(f"{i} {r.choice(SYLLABLES)}{r.randrange(3000)} {r.randrange(100000) / 100} {r.randrange(50)} {r.choice(SYLLABLES)} end\n" for i in range(600000)))
    return path


def make():
    done = DATA / "done"
    if done.exists():
        return DATA
    DATA.mkdir(parents=True, exist_ok=True)
    r = random.Random(7)
    text = words(16000000)
    (DATA / "words.txt").write_text(text)
    twitter = (SOURCES / "simdjson-data/jsonexamples/twitter.json").read_text()
    (DATA / "mixed.txt").write_text(twitter * (12000000 // len(twitter.encode())))
    (DATA / "ints.txt").write_text("".join(f"{r.getrandbits(r.randrange(4, 63)) - (1 << 20)}\n" for _ in range(1000000)))
    (DATA / "floats.txt").write_text("".join(f"{r.gauss(0, 1) * 10 ** r.randrange(-3, 6)!r}\n" for _ in range(500000)))
    (DATA / "words.gz").write_bytes(gzip.compress(text.encode(), 6, mtime=0))
    subprocess.run([SOURCES / "zstd/programs/zstd", "-q", "-3", "-f", DATA / "words.txt", "-o", DATA / "words.zst"], check=True)
    done.write_text("1")
    return DATA
