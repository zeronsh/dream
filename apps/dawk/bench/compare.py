import hashlib
import os
import statistics
import subprocess
import sys
import tempfile
import time

PLACE = os.path.dirname(os.path.abspath(__file__))
FIELDS = "for (i = 1; i <= NF; i++)"
REBUILT = [
    ("print every line", ["{ print }"], "access.log"),
    ("first field", ["{ print $1 }"], "access.log"),
    ("last field", ["{ print $NF }"], "access.log"),
    ("sum column", ["{ s += $7 } END { print s }"], "access.log"),
    ("count lines", ["END { print NR }"], "access.log"),
    ("count words", ["{ n += NF } END { print n }"], "words.txt"),
    ("word frequency", ["{ " + FIELDS + " n[$i]++ } END { for (w in n) print w, n[w] }"], "words.txt"),
    ("group by", ["-F,", "{ s[$5] += $4 } END { for (k in s) print k, s[k] }"], "sales.csv"),
    ("filter by number", ["$7 > 50000"], "access.log"),
    ("filter by text", ['$3 == "ERROR" { n++ } END { print n }'], "access.log"),
    ("filter by regex", ["/ERROR.*[0-9]+$/ { n++ } END { print n }"], "access.log"),
    ("gsub", ['{ gsub(/[0-9]+/, "#"); print }'], "access.log"),
    ("printf", ['{ printf "%d %.2f\\n", $1, $2 }'], "numbers.txt"),
    ("sum of a CSV column", ["-F,", "{ s += $3 } END { print s }"], "sales.csv"),
    ("reorder fields", ["{ print $3, $2, $1 }"], "access.log"),
    ("arithmetic loop", ["BEGIN { for (i = 0; i < 20000000; i++) s += i % 7; print s }"], None),
    ("recursive function", ["function f(n) { return n < 2 ? n : f(n - 1) + f(n - 2) } BEGIN { print f(30) }"], None),
    ("length and substr", ["{ n += length(substr($2, 2, 5)) } END { print n }"], "access.log"),
]
OWN = [
    ("assign a field", ['{ $2 = "x"; print }'], "access.log"),
    ("field 50 of 60", ["-F\t", "{ print $50 }"], "wide.tsv"),
    ("next to last field", ["-F\t", "{ print $(NF - 1) }"], "wide.tsv"),
    ("append to a string", ['BEGIN { for (i = 0; i < 100000; i++) s = s "ab"; print length(s) }'], None),
    ("array by number", ["BEGIN { for (i = 0; i < 3000000; i++) a[i] = i; for (i = 0; i < 3000000; i++) s += a[i]; print s }"], None),
    ("array of two keys", ["BEGIN { for (i = 0; i < 400; i++) for (j = 0; j < 800; j++) a[i, j] = i + j; for (k in a) { split(k, p, SUBSEP); s += p[1] * a[k] } print s }"], None),
    ("upper case", ["{ print toupper($0) }"], "words.txt"),
    ("drop repeated lines", ["!seen[$1 $2]++"], "words.txt"),
    ("keep and turn round", ["{ a[NR] = $0 } END { for (i = NR; i > 0; i--) print a[i] }"], "words.txt"),
    ("split a field", ['{ n += split($2, a, ":") } END { print n, a[1] }'], "access.log"),
    ("match and cut", ["match($0, /[0-9]+\\.[0-9]+/) { print substr($0, RSTART, RLENGTH) }"], "numbers.txt"),
    ("regex between fields", ["-F", "[ :]+", "{ print $4 }"], "access.log"),
    ("regex on a field", ["$3 ~ /^(ERR|WARN)/ { n++ } END { print n }"], "access.log"),
    ("four words at once", ["/ka|ligmarsulab|quel|tiuen/ { n++ } END { print n }"], "words.txt"),
    ("replace a letter", ['{ n += gsub(/a/, "") } END { print n }'], "words.txt"),
    ("paragraphs", ["-v", "RS=", "{ n += NF } END { print NR, n }"], "paragraphs.txt"),
    ("regex between records", ["-v", "RS=[ \n]+", "END { print NR }"], "paragraphs.txt"),
    ("a few long lines", ["{ print length($0), NF, $NF }"], "long.txt"),
    ("range of lines", ["/ERROR/, /INFO/ { n++ } END { print n }"], "access.log"),
    ("sort in awk", ["{ a[NR] = $1 } NR == 3000 { for (i = 2; i <= NR; i++) { v = a[i]; for (j = i - 1; j > 0 && a[j] > v; j--) a[j + 1] = a[j]; a[j + 1] = v } print a[1], a[NR]; exit }"], "words.txt"),
    ("join two files", ['NR == FNR { seen[$1] = $2; next } $1 in seen { n++ } END { print n }'], "numbers.txt words.txt"),
    ("3000 small files", ["FNR == 1 { n++ } END { print n, NR }"], "small"),
    ("254 MB, sum", ["{ s += $7 } END { print s }"], "huge.log"),
    ("254 MB, regex", ["/timeout|refused/ { n++ } END { print n }"], "huge.log"),
    ("start and stop", ["BEGIN { print 1 }"], None),
]


def files_of(data, name):
    if name is None:
        return []
    if name == "small":
        folder = os.path.join(data, "small")
        return [os.path.join(folder, f) for f in sorted(os.listdir(folder))]
    return [os.path.join(data, f) for f in name.split()]


def run(command, piped, keep=None):
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
    out = keep if keep else subprocess.DEVNULL
    reader = None
    if piped:
        reader = subprocess.Popen(["cat"], stdin=subprocess.PIPE, stdout=subprocess.DEVNULL)
        out = reader.stdin
    start = time.perf_counter()
    child = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.DEVNULL, env=env)
    _, status, used = os.wait4(child.pid, 0)
    child.returncode = status
    if reader:
        reader.stdin.close()
        reader.wait()
    return (time.perf_counter() - start) * 1000, (used.ru_utime + used.ru_stime) * 1000, status


def memory(command):
    with tempfile.NamedTemporaryFile(dir="/dev/shm") as told:
        run(["/usr/bin/time", "-q", "-f", "%M", "-o", told.name] + command, False)
        return int(open(told.name).read().split()[-1]) / 1024


def answer(command):
    with tempfile.TemporaryFile(dir="/dev/shm") as out:
        status = run(command, False, out)[2]
        out.seek(0)
        text = out.read()
    return status, hashlib.sha256(b"".join(sorted(text.splitlines(True)))).hexdigest(), hashlib.sha256(text).hexdigest()


def main():
    data, rounds = sys.argv[1], int(sys.argv[2])
    wanted = sys.argv[3] if len(sys.argv) > 3 and not "=" in sys.argv[3] else ""
    tools = [a.split("=", 1) for a in sys.argv[3:] if "=" in a]
    print("tools:", ", ".join("%s %d bytes" % (n, os.path.getsize(os.path.realpath(p))) for n, p in tools))
    print("times in ms: least of the wall, median of the wall, least of user + system, least of the wall into a pipe; memory in MB")
    for title, group in [("rebuilt", REBUILT), ("own", OWN)]:
        print("\n%-24s" % title + "".join("%35s" % n for n, _ in tools))
        for name, words, source in group:
            if wanted not in name:
                continue
            commands = [[path] + words + files_of(data, source) for _, path in tools]
            answers = [answer(c) for c in commands]
            true = answers[-1]
            seen = [[] for _ in tools]
            piped = [[] for _ in tools]
            for r in range(rounds):
                order = range(len(tools)) if r % 2 == 0 else reversed(range(len(tools)))
                for i in order:
                    seen[i].append(run(commands[i], False))
                    piped[i].append(run(commands[i], True)[0])
            line = "%-24s" % name
            for i in range(len(tools)):
                if answers[i][:2] != true[:2]:
                    line += "%35s" % "other answer"
                    continue
                walls = [s[0] for s in seen[i]]
                line += "%8.1f%7.1f%7.1f%7.1f%6.1f" % (min(walls), statistics.median(walls), min(s[1] for s in seen[i]), min(piped[i]), memory(commands[i]))
            print(line, flush=True)


main()
