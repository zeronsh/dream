import os, random, subprocess, sys
H = '/home/user/arena/hard/'
def sh(n, stdin, args=()): 
    p = subprocess.run([H + 'bin/' + n] + list(args), input=stdin.encode(), capture_output=True); return p.stdout.decode(), p.returncode
BUGS = {
 'calc': [('let b = self.pop(); let a = self.pop(); self.stack.push(a - b)', 'let a = self.pop(); let b = self.pop(); self.stack.push(a - b)'),
          ("                self.atom()?\n                self.code.push(Div)", "                self.product()?\n                self.code.push(Div)"),
          ("            self.code.push(Dup)\n", "")],
 'lru': [('self.last = before }', 'self.last = after }'), ("        let old = self.nodes[i].key.clone()\n        self.index.remove(old)\n", ""), ("            self.index.insert(moved.clone(), i)\n", "")],
 'avl': [("        self.nodes[l].right = i\n        self.refresh(i)\n        self.refresh(l)", "        self.nodes[l].right = i\n        self.refresh(l)\n        self.refresh(i)"),
         ("                self.nodes[i].right = top", "                self.nodes[i].left = top"), ("if key <= n.key {", "if key < n.key {")],
 'unpack': [('shift += 7', 'shift += 8'), ("for _ in 0..n + 2 { out.push(out[out.len - back]) }", "let from = out.len - back\n            for _ in 0..n + 2 { out.push(out[from]) }"), ('b = (b + a) % 65521', 'b = (b + a) % 65536')],
 'sched': [('Done { worker, job } => self.idle.push(worker)', 'Done { worker, job } => self.idle.push(job)'),
           ("            while self.events.peek() is Some(next) && next.time == now {\n                if self.events.pop() is Some(e) { self.happen(e) }\n            }\n", ""),
           ("waited += j.starts - j.arrives", "waited += j.ends - j.arrives")],
 'dates': [('while rest >= length(year, month)', 'while rest > length(year, month)'), ('let month = m - year * 12 + 1', 'let month = m - year * 12'), ('- self.weekday() + 3', '- self.weekday() + 4'), (' && (year % 100 != 0 || year % 400 == 0)', ' && year % 100 != 0')],
 'proof': [('if x < lo { lo } else if x > hi { hi } else { x }', 'if x < lo { lo } else if x < hi { hi } else { x }'), ('a + (b - a) / 2', '(a + b + 1) / 2'), ('if q * parts == total { q } else { q + 1 }', 'q + 1'), ('if width < len - at { at + width } else { len }', 'if at + width > len { at + width } else { len }')],
}
def broken(n):
    t = open(H + n + '.dream').read()
    for a, b in BUGS[n]:
        assert t.count(a) == 1, (n, a); t = t.replace(a, b)
    return t
R = random.Random(7)
def numbers(n):
    out = b''
    while n >= 128: out += bytes([n & 127 | 128]); n >>= 7
    return out + bytes([n])
def pack(data, damage=0):
    out, i, lit = numbers(len(data)), 0, b''
    def flush():
        nonlocal out, lit
        if lit: out += numbers((len(lit) - 1) << 1) + lit; lit = b''
    while i < len(data):
        best = (0, 0)
        for back in range(1, min(i, 300) + 1):
            k = 0
            while i + k < len(data) and data[i + k] == data[i + k - back]: k += 1
            if k > best[0]: best = (k, back)
        if best[0] >= 3: flush(); out += numbers((best[0] - 3) << 1 | 1) + numbers(best[1]); i += best[0]
        else: lit += data[i:i + 1]; i += 1
    flush(); a, b = 1, 0
    for x in data: a = (a + x) % 65521; b = (b + a) % 65521
    return (out + ((b << 16 | a) ^ damage).to_bytes(4, 'big')).hex() + '\n'
long = ' '.join(R.choice(['lorem', 'ipsum', 'dolor', 'sit', 'amet', 'elit']) for _ in range(9000)).encode()
IN = {
 'calc': [('1 + 2 * 3\n10 - 4 - 3\nx = 100 / 5 / 2\nx * -(2 - 5)\ny = x\n', ()), ('(1 + \n8 / (4 - 4)\n7 $ 2\nq\n9 - 2 * (3 - 1) - 1\n', ()), ('a = 7\nb = a - 10\na = b * b\na - b\nc = d = 3\n96 / 2 / 3 / 4\n96 / 2 * 3\n', ())],
 'lru': [('put a 1\nput b 2\nput c 3\nget a\nput d 4\nget b\nget c\n', ()), ('put a 1\nput b 2\nput c 3\ndrop a\nget c\nput d 4\nput c 5\ndrop zz\nget d\ndrop c\n', ()), ('put k 1\ndrop k\nget k\nput k 2\nget k\nput l 3\nput m 4\nput n 5\nget k\nput k 9\nget l\nget m\n', ()),
         (''.join(R.choice(['put %s %d\n' % (R.choice('abcdef'), R.randrange(99)), 'get %s\n' % R.choice('abcdef'), 'drop %s\n' % R.choice('abcdef')]) for _ in range(200)), ())],
 'avl': [('add 5\nadd 3\nadd 4\nadd 5\nbelow 5\nbelow 6\nnth 0\nnth 3\nnth 4\n', ()), ('fill 1000\nbelow 500\nnth 999\nnth 1000\nadd 5\nadd 5\nbelow 6\nnth 6\n', ()), (''.join('add %d\n' % R.randrange(-50, 50) for _ in range(300)) + ''.join('below %d\nnth %d\n' % (k, k * 5) for k in range(-10, 60)), ())],
 'unpack': [(pack(b'hello hello hello hello') + pack(b'aaaaaaaaaaaaaaaaaaaab'), ()), (pack(long[:700]) + pack(b'abc', 1) + pack(b'xyz')[:-4] + '\n' + '05zz\n', ()), (pack(long), ())],
 'sched': [('a 0 5\nb 1 3\nc 1 2 !\nd 5 1\ne 6 2 !\nf 6 1\n', ('2',)), ('one 0 4\ntwo 2 2\nthree 2 1 !\nfour 4 1 !\n', ()), (''.join('j%d %d %d%s\n' % (i, R.randrange(40), R.randrange(1, 9), ' !' * (R.random() < .3)) for i in range(40)), ('3',))],
 'dates': [('day 2026-12-22\ndays 2024-02-28 1\ndays 2024-02-28 2\ndays 2023-12-31 -365\nmonths 2024-01-31 1\n', ()), ('months 2024-01-31 -2\nmonths 2023-11-30 1\nbetween 1900-01-01 2001-01-01\nweek 2021-01-03\nweek 2026-12-31\nday 1900-02-29\nday 2000-02-29\nday 0001-01-01\ndays 2024-01-31 0\n', ()),
           (''.join('days 2019-%02d-15 %d\nweek 20%02d-01-0%d\n' % (R.randrange(1, 13), R.randrange(-2000, 2000), R.randrange(10, 40), R.randrange(1, 8)) for _ in range(60)), ())],
 'proof': [('clamp 50 20\nclamp -30 5\nclamp 3 9\nmiddle 3 9\nmiddle 3 4\nshare 10 3\nshare 9 3\nwindow 18 5\nwindow 3 5\n', ()), ('share 0 4\nmiddle 7 7\nmiddle 0 9223372036854775807\nwindow 20 3\nwindow 0 20\n', ())],
}
FIND = ' It has several mistakes. Find and fix all of them; keep everything else as it is.'
PROMPT = {
 'calc': 'The program `main.dream` is a calculator: it compiles each line of standard input to code for a small stack machine and prints its value. `+ - * /` have the usual precedence and group from the left, `NAME = EXPRESSION` sets a variable and has its value, variables that were never set are 0, `/` rounds toward zero. It prints `division by zero`, or `error at POSITION` for what is no expression.' + FIND,
 'lru': 'The program `main.dream` simulates a cache for 3 entries that throws out the least recently used one. Commands on standard input: `put KEY NUMBER`, `get KEY`, `drop KEY`; at the end it prints the entries, the most recently used first, and statistics. `get` and `put` both count as a use.' + FIND,
 'avl': 'The program `main.dream` keeps numbers in a balanced search tree (AVL) that also counts them. Commands on standard input: `add N`, `below N` (how many of the numbers, with repetitions, are less than N), `nth I` (the I-th smallest, from 0), `fill N` (adds many numbers). At the end it prints how many numbers there are, how many different ones, and the height of the tree, which must be that of a correctly balanced AVL tree.' + FIND,
 'unpack': '''The program `main.dream` unpacks compressed data; every line of standard input is one block in hex. The format: numbers are stored 7 bits per byte, lowest first, the top bit says that more follow. A block starts with the unpacked length. Then come parts, each with a number H: if H is even, H/2+1 bytes follow that are copied to the output; if H is odd, a number B follows, and (H-1)/2+3 bytes are copied from the output itself, starting B bytes before its end (the copy may run into the bytes that it writes). At the end is a checksum of the unpacked data, 4 bytes, highest first: Adler-32 (both sums are taken modulo 65521).''' + FIND,
 'sched': 'The program `main.dream` simulates workers (their number is the argument, default 1) that carry out jobs from standard input: `NAME ARRIVES TAKES`, with ` !` at the end if urgent. Whenever a worker is idle and a job waits, the job starts at once; urgent jobs go first, otherwise those that arrived first, and among those that arrived at the same time the one listed first. The idle worker with the lowest number takes it. All that happens at one moment (arrivals, finished jobs) comes before jobs start at that moment. It prints when each job ran, how long each worker was busy, and the sum of the times that jobs waited before they started.' + FIND,
 'dates': 'The program `main.dream` answers questions about dates of the Gregorian calendar on standard input: `day DATE` (weekday), `days DATE N` (N days later), `months DATE N` (N months later; the day is cut to the length of the month), `between DATE DATE`, `week DATE` (ISO week: weeks start on Monday, and a week belongs to the year that contains its Thursday).' + FIND,
 'proof': 'The compiler does not accept the contracts of `main.dream` because the functions `clamp`, `middle`, `share` and `window` are wrong. Fix their bodies. All `requires` and `ensures` and `main` must stay exactly as they are, and `assume` is not allowed.',
}
IDS = dict(zip(['h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'h7'], PROMPT))
def tasks(task, case):
    for id, n in IDS.items():
        cases = [case(*(lambda o: (o[0],))(sh(n, i, a)), i, a) for i, a in IN[n]]
        check = [('has', l.strip()) for l in open(H + n + '.dream') if l.strip().startswith(('requires', 'ensures'))] + [('lacks', 'assume')] if n == 'proof' else []
        task(id, 5, PROMPT[n], cases, files={'main.dream': broken(n)}, check=check)
