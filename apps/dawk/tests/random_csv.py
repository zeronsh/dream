import csv
import io
import os
import random
import subprocess
import sys
import tempfile

PIECES = ["a", "bc", "12", "-3.5", " ", ",", '"', '""', "\n", "\u00e9", "x" * 70, "", "word word", ",,", '","', "\t", "'"]


def rows(r):
    count = r.choice([1, 3, 20, 400])
    width = r.choice([1, 2, 5, 40])
    quoted = r.choice([0.0, 0.1, 0.6])
    out = []
    for _ in range(count):
        row = []
        for _ in range(r.randint(1, width)):
            if r.random() < quoted:
                row.append("".join(r.choice(PIECES) for _ in range(r.randint(0, 5))))
            else:
                row.append(r.choice(["", "a", "77", "plain text", "0.25", "y" * r.randint(0, 90)]))
        out.append([" "] if row == [""] else row)
    return out


def ask(tool, program, path):
    return subprocess.run([tool, "--csv", program, path], capture_output=True, env={"LC_ALL": "C"}, timeout=20).stdout


def main():
    tool, count, start = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    wrong = 0
    with tempfile.TemporaryDirectory(dir="/dev/shm") as place:
        path = os.path.join(place, "input.csv")
        for seed in range(start, start + count):
            r = random.Random(seed)
            data = rows(r)
            text = io.StringIO()
            how = r.choice([csv.QUOTE_MINIMAL, csv.QUOTE_ALL])
            csv.writer(text, lineterminator=r.choice(["\n", "\r\n"]), quoting=how).writerows(data)
            with open(path, "wb") as out:
                out.write(text.getvalue().encode())
            k = r.randint(1, 12)
            asked = [
                ('{ for (i = 1; i <= NF; i++) printf "%s\\037", $i; printf "\\036" }', lambda row: "".join(f + "\x1f" for f in row)),
                ('{ printf "%s\\037%d\\036", $NF, NF }', lambda row: row[-1] + "\x1f" + str(len(row))),
                ('{ printf "%%s\\036", $%d }' % k, lambda row: row[k - 1] if len(row) >= k else ""),
                ('{ n = split($0, t); printf "%%d\\037%%s\\036", n, t[%d] }' % k, lambda row: str(len(row)) + "\x1f" + (row[k - 1] if len(row) >= k else "")),
                ('{ $%d = "new"; printf "%%s\\036", $0 }' % min(k, 2), lambda row: " ".join((row + [""])[: min(k, 2) - 1] + ["new"] + row[min(k, 2) :])),
            ]
            for program, wanted in asked:
                if ask(tool, program, path) != "".join(wanted(row) + "\x1e" for row in data).encode():
                    wrong += 1
                    print("seed", seed, program)
    print(count, "files,", wrong, "wrong")
    sys.exit(wrong > 0)


main()
