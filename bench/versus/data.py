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
