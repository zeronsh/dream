import random

r = random.Random()

KEYS = [
    "a",
    "b",
    "id",
    "name",
    "a key that is much longer than thirty two bytes to be sure",
    "k\\u00e9",
    "é",
    "x\\/y",
    "q\\n",
    "\\u0061",
    "b\\\\",
    "",
    "0",
    "user",
    "\\ud83d\\ude00",
    "a\\u0000",
]


def num():
    k = r.random()
    if k < 0.3:
        return str(r.randint(-1000, 1000))
    if k < 0.5:
        return repr(r.random() * 10 ** r.randint(-9, 9))
    if k < 0.6:
        return str(r.randint(0, 10 ** r.randint(1, 40)))
    if k < 0.7:
        return "%d.%s" % (r.randint(0, 99), "0" * r.randint(0, 8) + str(r.randint(0, 10 ** r.randint(1, 30))))
    if k < 0.8:
        return "-0." + "0" * r.randint(1, 8) + r.choice(["", "1", "10"])
    return r.choice(
        ["0", "-0", "1e5", "1E-3", "1.50", "-0.0", "1e400", "0.1e+2", "123456789012345678", "0.1000", "1.0", "12345678901234567.25", "0.00001234", "0.0000001"]
    )


def key():
    k = r.random()
    if k < 0.6:
        return r.choice(KEYS)
    return "k%d" % r.randint(0, r.choice([5, 50, 3000]))


def text():
    k = r.random()
    if k < 0.5:
        return '"%s"' % r.choice(KEYS)
    return (
        '"'
        + "".join(r.choice(["a", "b ", "é", "😀", "\\n", '\\"', "\\u001f", "\\/", "\x7f", "zzzzzzzzzzzzzzz", "\\ud800"]) for _ in range(r.randint(0, 12)))
        + '"'
    )


def val(d, spaced, big):
    k = r.random()
    if d > (1 if big else 3) or k < 0.35:
        return num()
    if k < 0.55:
        return text()
    if k < 0.65:
        return r.choice(["true", "false", "null"])
    s = r.choice(["", "", "", " ", "\n  ", "\t"]) if spaced else ""
    if k < 0.8:
        return "[" + s + ("," + s).join(val(d + 1, spaced, big) for _ in range(r.randint(0, 5))) + s + "]"
    m = r.choice([0, 1, 3, 6, 20]) if not big else r.choice([3, 30])
    return "{" + s + ("," + s).join('"%s"%s:%s%s' % (key(), s[:1], s[:1], val(d + 1, spaced, big)) for _ in range(m)) + s + "}"


P = [
    ["."],
    ["-c", "."],
    ["-c", ".a"],
    ["-c", "keys?"],
    ["-c", "[..]|length"],
    ["-c", ".[]?|=numbers"],
    ["-c", 'map_values(select(type!="null"))?'],
    ["-c", ".a.b?"],
    ["-c", "{a,b}?"],
    ["-c", "to_entries?"],
    ["-Sc", "."],
    ["-sc", "."],
    ["-c", "[.[]?|numbers]|sort"],
    ["-c", "[.[]?|numbers+1]"],
    ["-c", "[.[]?]|sort"],
    ["-c", '.["a"+"b"]?=1'],
    ["-c", "[.[]?|strings|length]"],
    ["-c", "length?"],
    ["-c", "del(.a,.b)?"],
    ["-r", ".id?,.name?"],
    ["-ac", "."],
    ["--tab", "."],
    ["-c", "[paths]|length"],
    ["-c", ".[]?|.a?"],
    ["-sc", "group_by(.a?)?"],
    ["-c", "unique?"],
    ["-R", "."],
    ["-Rc", "[.,length]"],
    ["-c", "map(.a?)?"],
    ["-c", '(.[]?|select(type=="number"))|=.+1'],
]


def random_inputs(seed, count):
    r.seed(seed)
    for _ in range(count):
        spaced = r.random() < 0.4
        big = r.random() < 0.2
        docs = [
            (
                val(0, spaced, big)
                if r.random() < 0.2
                else "{" + ",".join('"%s":%s' % (key(), val(1, spaced, big)) for _ in range(r.choice([2, 5, 9]) if not big else r.choice([5, 80]))) + "}"
            )
            for _ in range(r.choice([1, 3, 8, 30]))
        ]
        if r.random() < 0.3:
            docs = docs * 3
        b = "\n".join(docs).encode("utf8", "surrogatepass") + (b"\n" if r.random() < 0.8 else b"")
        if r.random() < 0.35:
            b = bytearray(b)
            for _ in range(r.randint(1, 2)):
                j = r.randrange(len(b))
                k = r.random()
                if k < 0.4:
                    b[j] = r.choice(b'{}[]",:0e.-\\ \n\x00\xff\x01a')
                elif k < 0.7:
                    del b[j : j + r.choice([1, 1, 5])]
                else:
                    b[j:j] = bytes([r.choice(b'{}[]",:0e.-\\ \n\x80')])
                if not b:
                    b = bytearray(b"1")
            b = bytes(b)
        yield r.choice(P), b
