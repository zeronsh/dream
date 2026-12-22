import argparse
import gzip
import itertools
import os
import random
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

WORDS = ["foo", "bar", "Foo", "FOO", "foobar", "x", "xx", "1", "42", "é", "É", "ß", "word_a", "a-b", "(z)", "$5", "\t", "  ", '"q"', "\\n", "ſ"]
LINKS = {"links/file": "../plain/a.txt", "links/dir": "../code/lib", "links/broken": "nowhere"}
ENV = {"PATH": "/usr/bin:/bin", "HOME": "/nonexistent", "LC_ALL": "C", "TZ": "UTC"}
PATTERNS = [
    "foo", "bar", "o", "x+", "fo+", "(f)(o*)", "foo|bar", "[0-9]+", r"\w+", r"\s", "^", "$", "^foo", "foo$", "^$", "é", "(?i)É", r"\bfoo\b", "42",
    "foo.*bar", r"\.", "(?P<n>o+)b", "[^ ]+$", r"\S+ \S+", "nomatch", "(?i)foo", "word_a", ".*", "o?", r"\p{L}+", "(foo|x) (bar|1)", "line [0-9]*4",
    "(?x) f o o", "a{2}|b{1,3}", r"\Afoo", r"foo\z", "foobar|foo|word_a|42|xx|Foo|a-b|line|bar foo|FOO f|short|let", r"[a-z]{4,}", r"\w{5} ", r"(?:\pL{4})+\b", r"\x66oo", r"[[:alpha:]]+\(", r"foo(?:\w|-)",
]
LONG_PATTERNS = [r"foo\n", r"\n", r"o\n+b", "(?s)foo.*bar", "foo[^x]*x", r"\s+", r"x\s*\n\s*f"]
PERL_PATTERNS = [
    r"foo(?=bar)", r"foo(?!bar)", r"(?<=foo) bar", r"(?<!foo)bar", r"(\w)\1", r"(?i)(foo|bar).*\1", r"\b(\w+) \1\b", r"(?<n>o)\k<n>", r"(?>fo*)o", r"o++\b",
    r"foo\Kbar", r"^(?!.*foo).+$", r"(?=.*bar)(?=.*foo).*", r"\d++(?! )", r"x{1}(?=x)", r"[[:upper:]]\h", r"\Qfoo(\E|\(", r"(?<=\s|^)foo(?=\s|$)",
    r"(?<=(?<!x)x )\w+", r"\R", r"foo\n", r"(?s).(?<=\xc3)", r"é(?!x)", r"(?<=é) ", r"\w+(?<!o)\b", r"(?:(f)|b)\w*(?!\1)", r"\N{2}$",
]
PATH_ORDER = ["--sort", "path"]


def tree():
    r = random.Random(77)
    files = {}

    def text(count, end="\n", last=True):
        return end.join(" ".join(r.choice(WORDS) for _ in range(r.randint(0, 7))) for _ in range(count)) + (end if last else "")

    def add(path, content):
        files[path] = content if isinstance(content, bytes) else content.encode()

    add("plain/a.txt", text(12))
    add("plain/b.txt", text(6, last=False))
    add("plain/c.md", "foo\n\nbar\nfoo bar\n" * 3)
    add("plain/empty.txt", "")
    add("plain/nl.txt", "\n")
    add("plain/crlf.txt", text(9, "\r\n"))
    add("plain/words.txt", "foo foobar foo_bar foo-bar\nbarfoo foo.\n(foo)\n")
    add("plain/long.txt", " ".join(["foo bar 42"] * 60) + "\nshort foo\n" + "y" * 300 + " foo\n")
    add("plain/sp ace.txt", "foo 1\n")
    add("plain/many.txt", "".join(f"line {i}{' foo' if i % 7 == 0 else ''}\n" for i in range(60)))
    add("code/main.rs", 'fn main() {\n    let foo = 42;\n    println!("{foo}");\n}\n')
    add("code/lib/util.c", "#include <foo.h>\nint foo(int x) {\n\treturn x + 1;\n}\n")
    add("code/lib/util.h", "int foo(int x);\n")
    add("code/lib/deep/x.py", 'def foo():\n    return "bar"\n')
    add("code/Makefile", "all: foo\n\tcc foo.c\n")
    add("code/README.md", "# foo\n\nSee bar.\n")
    add("code/a.test.js", "foo();\n")
    add("code/UP.TXT", "FOO\n")
    add("odd/nul.dat", b"foo x\nbar\0 foo\nfoo 1\n")
    add("odd/late.dat", text(20).encode() + b"foo\n\0bar\nfoo\n")
    add("odd/bad.txt", b"foo \xff\xfe bar\n\xc3 foo\n x\xe2\x82 1\nfoo\n")
    add("odd/zeros.txt", text(8, "\0"))
    add("odd/bom8.txt", b"\xef\xbb\xbffoo bar\nfoo\n")
    add("odd/u16le.txt", b"\xff\xfe" + text(9).encode("utf-16le"))
    add("odd/u16be.txt", b"\xfe\xff" + text(9).encode("utf-16be"))
    add("odd/latin.txt", "foo é bar\nß\n".encode("latin1"))
    add(b"odd/n\xff.txt".decode("utf8", "surrogateescape"), "foo\n")
    add("rules/.gitignore", "*.log\n/top.txt\nbuild/\n!keep.log\n**/gen/*.c\n")
    add("rules/.git/HEAD", "ref: refs/heads/main\n")
    add("rules/.git/info/exclude", "excluded.txt\n")
    add("rules/.ignore", "ignored.txt\n!a.log\n")
    add("rules/.rgignore", "rg.txt\n")
    add("rules/sub/.gitignore", "*.h\n!/gen/g.h\nq?.txt\n[ab]*.md\n")
    names = "a.log keep.log top.txt sub/top.txt build/o.txt sub/build/o.txt sub/gen/g.c sub/gen/g.h excluded.txt ignored.txt rg.txt .hidden/x.txt .dot"
    for name in names.split() + ["sub/q1.txt", "sub/b.md", "sub/c.md"]:
        add("rules/" + name, "foo\n")
    add("norepo/.gitignore", "*.log\n")
    add("norepo/.ignore", "*.tmp\n")
    for name in ["a.log", "b.txt", "c.tmp"]:
        add("norepo/" + name, "foo\n")
    packed = gzip.compress(b"foo\nbar\nfoo bar\n", mtime=0)
    add("packed/a.txt.gz", packed)
    add("packed/two.gz", packed + packed)
    add("packed/a.tgz", packed)
    add("packed/fake.gz", "foo\n")
    add("packed/cut.gz", packed[:-9])
    add("packed/plain.txt", "foo\n")
    add("packed/bin.gz", gzip.compress(b"foo\0\nfoo\n", mtime=0))
    add("packed/a.zst", subprocess.run(["zstd", "-19", "-c"], input=b"foo\nbar\nfoo bar\n" * 9, capture_output=True).stdout)
    add("lists/pats", "foo\n4.\n")
    add("lists/none", "")
    add("lists/blank", "foo\n\n")
    add("lists/ig", "*.rs\nplain/\n")
    return files


def fixed():
    cases = []

    def add(*words, order="$", stdin=""):
        cases.append((order, stdin, list(words)))

    alone = "-n -N -H -I -i -S -s -v -w -x -c -l --files-without-match --count-matches -o -b --column --vimgrep --heading --json -q -a --binary -0"
    alone += " --null-data --crlf --trim -z -L -u -uu -uuu --hidden --no-ignore --no-unicode --passthru --stats -p -U --no-mmap --include-zero"
    for flag in [""] + alone.split():
        for pattern, place in [("foo", "."), ("Foo|b.r", "plain"), ("foo", "odd")]:
            add(*([flag] if flag else []), *PATH_ORDER, pattern, place)
    several = [
        "-A 1", "-B 2", "-C1", "-m1", "-m 0", "-r <$0>", "-M20", "-M20 --max-columns-preview", "--color=always", "--color always -o",
        "--color=always --heading -C1", "--color=always -r X", "-n --context-separator ## -C1", "--no-context-separator -C1", "--field-match-separator | -n",
        "--field-context-separator | -nC1", "-c --include-zero", "-o -b", "-v -c", "-on --column", "-U -c", "-d1", "--max-depth 2", "--max-filesize 20",
        "-E latin1", "-E utf-16le", "--path-separator |", "-iw", "-inH", "-vn -C1", "-Fx", "-nr $1", "--stop-on-nonmatch", "-m2 -A3", "--sortr path",
        "--sort modified", "--json -C1", "--vimgrep -C1", "-l -0", "-c -0", "--trim -C1", "--max-bytes 10",
    ]
    for flags in several:
        for pattern, place in [("foo", "plain"), ("(o+)b?", "code"), ("foo", "odd")]:
            add(*PATH_ORDER, *flags.split(), "-e", pattern, place)
    walks = [
        "", "--hidden", "-u", "-uu", "--no-ignore-vcs", "--no-ignore-dot", "--no-ignore-exclude", "--no-ignore-parent", "--no-require-git", "--no-ignore-files",
        "--no-ignore --hidden -g !.git", "-L", "-g *.txt", "-g !*.txt", "--iglob *.TXT", "-g *.log", "-g sub", "-g sub/**", "-g /a*", "--ignore-file lists/ig",
        "-tc", "-tc -trust", "-Tc", "-t all", "-T all", "--max-depth 1", "--type-add q:*.log -tq", "--type-clear c --type-add c:*.h -tc",
        "--type-add n:include:c,rust -tn", "-g {a,b}*", "-g [!a-c]*", "-g !sub -g sub/c.md", "--glob-case-insensitive -g *.txt",
    ]
    for places in [["."], ["rules"], ["rules/sub"], ["norepo"], ["code"], ["links"], ["rules", "norepo", "code/main.rs"]]:
        for flags in walks:
            add("--files", *PATH_ORDER, *flags.split(), *places)
    for name in ["pats", "none", "blank", "missing"]:
        add("-f", "lists/" + name, *PATH_ORDER, "plain")
    rest = """
        -f lists/pats -ebar --sort path plain
        -c -f lists/pats -v --sort path plain
        nomatch . | foo missing | foo missing plain/a.txt | ( . | a{ . | [z-a] . | \\p{Nope} . | --nope | -A x foo | --sort size foo | -t nope foo | -E nope foo
        --color no foo | -g [ foo | foo\\n plain | -q foo missing plain/a.txt | -q nomatch missing | -l foo plain/a.txt missing | --no-messages foo missing
        -M foo | -uuuu foo | --files missing | -F -e( -e[ --sort path . | -e -foo plain | -- -foo plain | foo -- plain/a.txt | -e foo -ebar plain/a.txt
        --regexp=foo plain/a.txt | -e=foo plain/a.txt | -nfoo | -ce foo plain/a.txt | -A1B1 foo plain/a.txt | -A1 -C2 foo plain/many.txt
        -C2 -A1 foo plain/many.txt | -B1 -C3 -A0 foo plain/many.txt | --no-ignore --ignore --files --sort path rules
        --hidden --no-hidden --files --sort path rules | -i -s FOO plain/a.txt | -S Foo plain/a.txt | -S foo plain/a.txt | -S \\Wfoo plain/a.txt
        -c -l foo plain/a.txt | -l -c foo plain/a.txt | --json -l foo plain/a.txt | -w -x foo plain/words.txt | -x -w foo plain/words.txt
        -w foo- plain/words.txt | -or [$0] \\w+ plain/words.txt | --count --only-matching foo plain/words.txt | -vo foo plain/words.txt
        --column -v foo plain/words.txt | -0 --files --sort path plain
    """
    for pattern in PERL_PATTERNS:
        for flags, place in [("-n", "."), ("-o -i", "plain"), ("-w -c", "code"), ("-r <$0|$1>", "plain"), ("--vimgrep -v", "odd"), ("-x", ".")]:
            add("-P", *flags.split(), *PATH_ORDER, "-e", pattern, place)
    for line in rest.strip().splitlines():
        for words in line.split(" | "):
            add(*words.split())
    add("-w", "", "plain/words.txt")
    for name in ["plain/a.txt", "odd/u16le.txt", "odd/nul.dat", "odd/bad.txt", "plain/empty.txt", "packed/a.txt.gz"]:
        for words in ["foo", "-c foo", "foo -", "-H foo", "--json foo", "-l foo", "-z foo", "--files-without-match foo", "-U o\\n"]:
            add(*words.split(), stdin=name)
    for words in ["foo", "-c foo", "-l foo", "--files", "-n foo", "--count-matches o", "-o foo"]:
        add(*words.split(), ".", order="~")
    return cases


SWITCHES = [
    (0.35, "-n"), (0.1, "-i"), (0.05, "-S"), (0.1, "-v"), (0.1, "-w"), (0.06, "-x"), (0.05, "-F"), (0.07, "-c"), (0.05, "--count-matches"), (0.06, "-l"),
    (0.05, "--files-without-match"), (0.05, "--json"), (0.02, "-q"), (0.02, "--include-zero"), (0.12, "-o"), (0.1, "--column"), (0.1, "-b"),
    (0.07, "--vimgrep"), (0.08, "-H"), (0.08, "-I"), (0.12, "--heading"), (0.04, "--passthru"), (0.06, "--max-columns-preview"), (0.08, "--trim"),
    (0.12, "--color=always"), (0.04, "--stats"), (0.05, "-0"), (0.04, "--null-data"), (0.05, "--crlf"), (0.07, "-a"), (0.05, "--binary"), (0.02, "-u"),
    (0.02, "-uu"), (0.02, "-uuu"), (0.03, "--no-context-separator"), (0.03, "--stop-on-nonmatch"), (0.05, "--no-mmap"), (0.04, "--no-unicode"), (0.05, "-z"),
    (0.05, "-L"), (0.12, "--hidden"), (0.06, "--no-ignore"), (0.04, "--no-ignore-vcs"), (0.03, "--no-ignore-dot"), (0.03, "--no-ignore-parent"),
    (0.03, "--no-ignore-exclude"), (0.05, "--no-require-git"), (0.02, "--no-ignore-files"), (0.02, "--glob-case-insensitive"),
]
GLOBS = "*.txt !*.txt rules/** !sub b* /plain *.{rs,c} !**/lib/** code/ [a-c].* *.TXT .* !.git **/deep plain/*.md !plain/a*".split()
VALUES = [
    (0.1, "-A", "01234"), (0.1, "-B", "01234"), (0.1, "-C", "01234"), (0.12, "-m", "01234"), (0.12, "-r", ["X", "[$0]", "$1", "${n}!", "<$2$1>", "$$"]),
    (0.1, "-M", ["1", "7", "12", "20", "30"]), (0.03, "--colors", ["match:fg:blue", "match:none", "highlight:bg:yellow", "path:fg:255,0,1"]),
    (0.03, "--context-separator", ["", "X", "\\t"]), (0.03, "--field-match-separator", "|"), (0.03, "--field-context-separator", ["\\t"]),
    (0.02, "--path-separator", "|"), (0.04, "-E", ["utf-16le", "latin1", "none", "utf-8"]), (0.1, "-t", ["c", "rust", "txt", "py", "md", "make", "all"]),
    (0.1, "-t", ["c", "rust", "txt"]), (0.1, "-T", ["c", "rust", "txt", "js"]), (0.2, "-g", GLOBS), (0.1, "-g", GLOBS), (0.08, "--iglob", GLOBS),
    (0.06, "--max-depth", "0123"), (0.04, "--max-filesize", ["5", "20", "1K"]), (0.04, "--ignore-file", ["lists/ig"]), (0.02, "--type-add", ["odd:*.dat"]),
]
FOLDERS = [".", "plain", "rules", "rules/sub", "code", "code/lib/", "odd", "norepo", "packed", "links", "rules/build", "rules/.hidden"]


def at_random(seed, files):
    r = random.Random(seed)
    words = [flag for chance, flag in SWITCHES if r.random() < chance]
    for chance, flag, values in VALUES:
        if r.random() < chance:
            words += [flag, r.choice(values)]
    across = r.random() < 0.1
    if across:
        words.append("-U")
        if r.random() < 0.3:
            words.append("--multiline-dotall")
    listing = r.random() < 0.15
    patterns = [r.choice(PATTERNS + (LONG_PATTERNS * 4 if across else []))]
    while r.random() < 0.12:
        patterns.append(r.choice(PATTERNS))
    if not across and r.random() < 0.1:
        words.append("-P")
        patterns = [r.choice(PERL_PATTERNS + PATTERNS) for _ in patterns]
    named = [name for name in files if not name.startswith(("rules", "lists", "norepo"))]
    stdin = ""
    where = r.random()
    if where < 0.35:
        places = [r.choice(named)]
    elif where < 0.5:
        places = r.sample(named, r.randint(2, 4))
    elif where < 0.55:
        places, stdin = ["-"], r.choice(named)
    elif where < 0.85:
        places = r.sample(FOLDERS, r.randint(1, 2))
    else:
        places = ["./"]
    clashes = [("-U", "-w"), ("-U", "--null-data"), ("--vimgrep", "--null-data"), ("-U", "-v"), ("-m", "-v")]
    for one, other in clashes:
        if one in words and other in words:
            words.remove(other)
    if "--crlf" in words and any(p in ("^$", "^", "$", ".*", "o?") for p in patterns):
        words.remove("--crlf")
    words += ["--sort" if r.random() < 0.8 else "--sortr", r.choice(["path", "path", "modified"])]
    if listing:
        words += ["--files", "--"]
    elif r.random() < 0.05:
        words += ["-f", r.choice(["lists/pats", "lists/none", "lists/blank"]), "--"]
    elif len(patterns) == 1:
        words += ["--", patterns[0]]
    else:
        words += ["-e" + p for p in patterns] + ["--"]
    return "$", stdin, words + places


def raw(text):
    return text.encode("utf8", "surrogateescape")


def escape(data):
    named = {10: "\\n", 9: "\\t", 92: "\\\\"}
    return "".join(named.get(b) or (chr(b) if 32 <= b < 127 else f"\\x{b:02x}") for b in data)


def make(files, root):
    lines = []
    folders = {"links"}
    for path in files:
        while "/" in path:
            path = path.rsplit("/", 1)[0]
            folders.add(path)
    for folder in sorted(folders):
        os.makedirs(os.path.join(root, folder), exist_ok=True)
        lines.append(f"dir\t{folder}\t755\t1600000000")
    for i, (path, content) in enumerate(files.items()):
        time = 1600000000 + i * 7919 % 1000
        place = os.path.join(root, path)
        with open(place, "wb") as f:
            f.write(content)
        os.utime(place, (time, time))
        lines.append(f"text\t{escape(raw(path))}\t644\t{time}\t{escape(content)}")
    for path, target in LINKS.items():
        os.symlink(target, os.path.join(root, path))
        lines.append(f"link\t{path}\t{target}")
    return "\n".join(lines) + "\n"


def without_times(out):
    return re.sub(rb'("nanos":|"human":"| bytes searched\n|seconds spent searching\n)[0-9.]+', rb"\1", out)


def run(program, case, root):
    _, stdin, words = case
    source = open(os.path.join(root, stdin), "rb") if stdin else subprocess.DEVNULL
    try:
        done = subprocess.run([program] + [raw(w) for w in words], cwd=root, env=ENV, stdin=source, capture_output=True, timeout=10)
    except subprocess.TimeoutExpired:
        return 99, b"no end", b""
    return done.returncode, without_times(done.stdout), done.stderr


def pieces(out):
    return sorted(re.split(rb"[\n\0| ]", out))


def judged(case, original, program, root):
    wanted, got = run(original, case, root), run(program, case, root)
    same = wanted[0] == got[0] and (wanted[1] == got[1] or case[0] == "~" and pieces(wanted[1]) == pieces(got[1]))
    return case, same, wanted, got


def record(folder, spec, good, most):
    seen = set()
    with open(os.path.join(folder, "tree"), "w") as f:
        f.write(spec)
    with open(os.path.join(folder, "cases"), "w") as f:
        for (order, stdin, words), wanted in good:
            key = stdin, tuple(words)
            if key in seen or len(wanted[1]) > most:
                continue
            seen.add(key)
            source = "<" + escape(raw(stdin)) if stdin else ""
            f.write(f"{order} {wanted[0]}{source}" + "".join("\t" + escape(raw(w)) for w in words) + "\n")
            parts = wanted[1].split(b"\n")
            last = parts.pop()
            for part in parts:
                f.write(f" {escape(part)}\\n\n")
            if last:
                f.write(f" {escape(last)}\n")
    print(len(seen), "cases recorded")


def main():
    args = argparse.ArgumentParser()
    args.add_argument("original")
    args.add_argument("program")
    args.add_argument("--seed", type=int, default=1)
    args.add_argument("--count", type=int, default=1000)
    args.add_argument("--jobs", type=int, default=os.cpu_count())
    args.add_argument("--show", type=int, default=10)
    args.add_argument("--record", help="folder for the cases both agree on")
    args.add_argument("--most", type=int, default=1200)
    args = args.parse_args()
    outside = tempfile.mkdtemp(prefix="dgrep-")
    root = os.path.join(outside, "t")
    files = tree()
    spec = make(files, root)
    cases = fixed() + [at_random(args.seed * 1000003 + k, files) for k in range(args.count)]
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(lambda case: judged(case, args.original, args.program, root), cases))
    shutil.rmtree(outside)
    good = [(case, wanted) for case, same, wanted, _ in results if same]
    bad = sorted((r for r in results if not r[1]), key=lambda r: len(r[0][2]))
    print(len(good), "agree,", len(bad), "differ")
    for (_, stdin, words), _, wanted, got in bad[: args.show]:
        print("----", " ".join(shlex.quote(w) for w in words), "<" + stdin if stdin else "")
        if wanted[0] != got[0]:
            print("  exit", wanted[0], got[0], wanted[2][:200], got[2][:200])
        for a, b in itertools.zip_longest(wanted[1].split(b"\n"), got[1].split(b"\n")):
            if a != b:
                print("  wanted", a and a[:200], "\n  got   ", b and b[:200])
                break
    if args.record:
        record(args.record, spec, good, args.most)
    sys.exit(0 if args.record or not bad else 1)


if __name__ == "__main__":
    main()
