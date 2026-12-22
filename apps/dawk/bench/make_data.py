import os
import random
import sys

place = sys.argv[1]
scale = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0
os.makedirs(place, exist_ok=True)
random.seed(20261222)

METHODS = ["GET", "GET", "GET", "POST", "PUT", "DELETE"]
PATHS = ["/", "/index.html", "/api/v1/users", "/api/v1/orders", "/static/app.js", "/static/site.css", "/login", "/search?q=term"]
LEVELS = ["INFO", "INFO", "INFO", "INFO", "WARN", "ERROR", "DEBUG"]
AGENTS = ["Mozilla/5.0", "curl/8.4.0", "Googlebot/2.1", "python-requests/2.31"]
SYLLABLES = ["ta", "ri", "mo", "ne", "sul", "ka", "ver", "dan", "ti", "o", "quel", "ist", "ab", "por", "en", "u", "lig", "mar"]


def write(name, lines, count):
    target = os.path.join(place, name)
    with open(target, "w", newline="") as out:
        block = [lines(i) for i in range(20000)]
        done = 0
        while done < count:
            size = min(20000, count - done)
            out.write("".join(block[random.randrange(20000)] if done else block[i] for i in range(size)))
            done += size


def log_line(i):
    return "10.%d.%d.%d 2026-12-%02dT%02d:%02d:%02d %s %s %s %d %d %.3f %s\n" % (
        random.randrange(4), random.randrange(256), random.randrange(256), random.randrange(1, 29), random.randrange(24),
        random.randrange(60), random.randrange(60), random.choice(LEVELS), random.choice(METHODS), random.choice(PATHS),
        random.choice([200, 200, 200, 301, 404, 500]), random.randrange(100, 90000), random.random() * 3, random.choice(AGENTS))


def csv_line(i):
    return "%d,%s,%.2f,%d,%s,%s,%d\n" % (
        i, word(), random.random() * 10000, random.randrange(1000), random.choice(["north", "south", "east", "west"]),
        word(), random.randrange(10 ** 9))


def word():
    return "".join(random.choice(SYLLABLES) for _ in range(random.randrange(1, 5)))


WORDS = [word() for _ in range(30000)]


def text_line(i):
    return " ".join(WORDS[int(random.paretovariate(0.6)) % len(WORDS)] for _ in range(random.randrange(3, 16))) + "\n"


def wide_line(i):
    return "\t".join(str(random.randrange(100000)) for _ in range(100)) + "\n"


def number_line(i):
    return "%d %.6f\n" % (random.randrange(-10 ** 6, 10 ** 6), random.gauss(0, 1000))


write("access.log", log_line, int(600000 * scale))
write("sales.csv", csv_line, int(800000 * scale))
write("words.txt", text_line, int(500000 * scale))
write("wide.tsv", wide_line, int(60000 * scale))
write("numbers.txt", number_line, int(1500000 * scale))
write("huge.log", log_line, int(3000000 * scale))
write("paragraphs.txt", lambda i: text_line(i) if i % 5 else "\n", int(500000 * scale))
write("long.txt", lambda i: " ".join(WORDS[random.randrange(len(WORDS))] for _ in range(4000)) + "\n" if i < 60 else "\n", 60)
small = os.path.join(place, "small")
os.makedirs(small, exist_ok=True)
for i in range(3000):
    with open(os.path.join(small, "f%04d" % i), "w") as out:
        out.write("".join(log_line(0) for _ in range(random.randrange(1, 20))))
