import json, os, pathlib, random, sys

SYLLABLES = "ka lo mi ter ran su vel o den pha ri quo ax ne bur yl".split()
TOWNS = "Aberdeen Bergen Coimbra Delft Esbjerg Ferrara Göteborg Hamburg Innsbruck Jönköping".split()
AGENTS = ["Mozilla/5.0 (X11; Linux x86_64; rv:143.0) Gecko/20100101 Firefox/143.0", "Mozilla/5.0 (iPhone; CPU iPhone OS 19_1 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko)", "curl/8.16.0", "Prometheus/3.6.0"]


def word(r):
    return "".join(r.choice(SYLLABLES) for _ in range(r.randint(1, 4)))


def vocabulary(r, count):
    return list(dict.fromkeys(word(r) for _ in range(count)))


def orders(r, path, count):
    def item():
        return {"sku": f"{r.randrange(10**8):08}", "name": f"{word(r)} {word(r)}", "amount": r.randint(1, 9), "price": r.randrange(100, 99999) / 100}

    def order(n):
        who = word(r).capitalize()
        note = [None, None, "leave it at the door", 'he said: "ring twice"\nthen wait'][r.randrange(4)]
        address = {"street": f"{word(r).capitalize()} {r.randint(1, 300)}", "town": r.choice(TOWNS), "x": r.randrange(-18000000, 18000000) / 100000, "y": r.randrange(-9000000, 9000000) / 100000}
        return {"id": 10**9 + n, "customer": who, "email": f"{who.lower()}{n}@example.com", "paid": r.random() < 0.8, "note": note, "address": address, "items": [item() for _ in range(r.randint(1, 6))]}

    with open(path, "w") as f:
        json.dump([order(n) for n in range(count)], f, ensure_ascii=False, separators=(",", ":"))


def prose(r, path, size):
    words = vocabulary(r, 60000)
    weights = [1 / (n + 2) for n in range(len(words))]
    with open(path, "w") as f:
        left = size
        while left > 0:
            line = []
            for w in r.choices(words, weights, k=2000):
                line.append(w.capitalize() if r.random() < 0.1 else w)
                line.append(r.choice([" ", " ", " ", " ", " ", ", ", ". ", "\n", " (", "; "]))
            text = "".join(line)
            f.write(text)
            left -= len(text)


def log(r, path, count):
    paths = [f"/{r.choice(['shop', 'api/v2', 'static', 'news', 'user'])}/{word(r)}/{r.randrange(500)}" for _ in range(8000)]
    weights = [1 / (n + 3) for n in range(len(paths))]
    hosts = [f"{r.randrange(1, 224)}.{r.randrange(256)}.{r.randrange(256)}.{r.randrange(256)}" for _ in range(20000)]
    with open(path, "w") as f:
        for n, where in enumerate(r.choices(paths, weights, k=count)):
            if r.random() < 0.002:
                f.write("\x16\x03\x01 broken\n")
                continue
            second = n * 86400 // count
            when = f"26/Dec/2026:{second // 3600:02}:{second // 60 % 60:02}:{second % 60:02} +0000"
            what = r.choices(["GET", "POST", "HEAD"], [90, 8, 2])[0]
            status = r.choices([200, 304, 404, 301, 500], [85, 8, 4, 2, 1])[0]
            f.write(f'{r.choice(hosts)} - - [{when}] "{what} {where} HTTP/1.1" {status} {r.randrange(200, 60000)} "-" "{r.choice(AGENTS)}" {r.randrange(1, 900) / 1000:.3f}\n')


def tree(r, path, count):
    words = vocabulary(r, 5000)
    for n in range(count):
        folder = path / f"part{n % 40:02}" / f"{words[n % 97]}{n % 97:02}"
        folder.mkdir(parents=True, exist_ok=True)
        lines = []
        for k in range(max(1, int(r.paretovariate(1.2) * 60)) % 4000):
            indent = " " * (4 * r.randrange(4))
            lines.append(f"{indent}let {r.choice(words)}_{r.choice(words)} = {r.choice(words)}({r.randrange(1000)}, {r.choice(words)});")
            if r.random() < 0.001:
                lines.append(f"{indent}// TODO_LATER: {r.choice(words)}")
        (folder / f"{r.choice(words)}{n}.{r.choice(['rs', 'c', 'txt', 'dream'])}").write_text("\n".join(lines) + "\n")


KINDS = {
    "orders.json": lambda r, p: orders(r, p, 100000),
    "prose.txt": lambda r, p: prose(r, p, 80_000_000),
    "access.log": lambda r, p: log(r, p, 700000),
    "tree": lambda r, p: tree(r, p, 20000),
}


def make(place, names=KINDS):
    place.mkdir(parents=True, exist_ok=True)
    for name in names:
        path = place / name
        if path.exists():
            continue
        unfinished = place / f"{name}.new"
        KINDS[name](random.Random(name), unfinished)
        os.rename(unfinished, path)


if __name__ == "__main__":
    make(pathlib.Path(sys.argv[1]), sys.argv[2:] or KINDS)
