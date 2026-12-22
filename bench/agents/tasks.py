import json, os, sys, random, collections, heapq, math, textwrap
R = random.Random(7)
T = []
def task(id, level, prompt, cases, files=None, check=None, fixtures=None, command='run'):
    T.append(dict(id=id, level=level, prompt=prompt, cases=cases, files=files or {}, check=check or [], fixtures=fixtures or {}, command=command))
def case(out, stdin='', args=(), exit=0, err=''):
    return dict(out=out, stdin=stdin, args=list(args), exit=exit, err=err)
START = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'start')
def start(n): return open(os.path.join(START, n)).read()

task('p01', 1, 'Print `Hello, NAME!` for each command line argument, one per line. Without arguments print `Hello, world!`.',
  [case('Hello, world!\n'), case('Hello, Ada!\nHello, Bo!\n', args=['Ada', 'Bo'])])

def p02(t):
    n = [int(w) for w in t.split() if w.lstrip('-').isdigit()]
    return f'count {len(n)}\nsum {sum(n)}\nmin {min(n)}\nmax {max(n)}\n' if n else 'no numbers\n'
s = ['3 4\n-7 x 12\n', '', 'a b\n', '1000000000000 5\n\n-2000000000000\n']
task('p02', 1, 'Read all of standard input. It holds words separated by white space. Ignore words that are not integers (they fit in 64 bits). Print four lines: `count N`, `sum N`, `min N`, `max N`. If there is no integer at all, print only `no numbers`.', [case(p02(t), t) for t in s])

def p03(n, a, b): return ''.join(('Fizz' if i % a == 0 else '') + ('Buzz' if i % b == 0 else '') + ('' if i % a == 0 or i % b == 0 else str(i)) + '\n' for i in range(1, n + 1))
task('p03', 1, 'The arguments are N A B (positive integers). For every i from 1 to N print one line: `Fizz` if i is divisible by A, `Buzz` if by B, `FizzBuzz` if by both, else the number. If there are not exactly three arguments that are positive integers, print `usage: N A B` to standard error and exit with status 1.',
  [case(p03(15, 3, 5), args=['15', '3', '5']), case(p03(8, 2, 4), args=['8', '2', '4']), case('', args=['8', 'x', '4'], exit=1, err='usage: N A B'), case('', args=['8', '0', '4'], exit=1, err='usage: N A B'), case('', exit=1, err='usage: N A B')])

def p04(t):
    w = ''.join(c.lower() if c.isalpha() and c.isascii() else ' ' for c in t).split()
    return ''.join(f'{n:>5} {k}\n' for k, n in sorted(collections.Counter(w).items(), key=lambda x: (-x[1], x[0]))[:10])
s = ['the cat and the dog. The end, and THE cat!\n', ' '.join(R.choice('ab cde fgh ij k lmn op qrs tu vw xyz foo bar'.split()) for _ in range(500)), 'one\n']
task('p04', 2, 'Read text from standard input. A word is a run of ASCII letters; case is ignored (print lower case). Print the 10 most frequent words, one per line: the count right-aligned in 5 columns, a space, the word. Order by count descending, then alphabetically.', [case(p04(t), t) for t in s])

def p05(t):
    g = {}
    for l in t.splitlines()[1:]:
        a = l.split(',')
        if len(a) == 3: g.setdefault(a[1], []).append(float(a[2]))
    return ''.join(f'{k}: {len(v)} rows, total {sum(v):.2f}, mean {sum(v)/len(v):.2f}\n' for k, v in sorted(g.items()))
f1 = 'id,group,value\n1,red,2.5\n2,blue,4.25\n3,red,1\n4,green,-3.125\n'
f2 = 'id,group,value\n' + ''.join(f'{i},{R.choice("pqrs")},{R.randrange(0,4000)/16}\n' for i in range(60))
task('p05', 2, 'The first argument is the path of a CSV file with the header `id,group,value` (no quoting; value is a decimal number). For each group, in alphabetical order, print `GROUP: N rows, total T, mean M` with two decimals for T and M. If the file cannot be read, the program must exit with status 1 and say something on standard error.',
  [case(p05(f1), args=['one.csv']), case(p05(f2), args=['two.csv']), case('', args=['missing.csv'], exit=1)], fixtures={'one.csv': f1, 'two.csv': f2})

def p06(k, t):
    return ''.join(chr((ord(c) - (b := 65 if c.isupper() else 97) + k) % 26 + b) if c.isascii() and c.isalpha() else c for c in t)
task('p06', 2, 'Caesar cipher. The first argument is `encode` or `decode`, the second an integer key (may be negative or larger than 26). Read text from standard input and write it with every ASCII letter shifted by the key around the alphabet, keeping case; `decode` shifts back. Everything else, including non-ASCII text, stays as it is.',
  [case(p06(3, 'Hello, Wörld xyz!\n'), 'Hello, Wörld xyz!\n', ['encode', '3']), case(p06(-3, 'Khoor abc\n'), 'Khoor abc\n', ['decode', '3']), case(p06(-29, 'Zebra → ant\n'), 'Zebra → ant\n', ['encode', '-29'])])

def p07(t):
    a, b = [[[int(x) for x in r.split()] for r in m.strip().split('\n')] for m in t.split('\n\n')]
    if len(a[0]) != len(b): return 'cannot multiply 2x3 by 2x3\n'
    return ''.join(' '.join(str(sum(r[k] * b[k][j] for k in range(len(b)))) for j in range(len(b[0]))) + '\n' for r in a)
s = ['1 2 3\n4 5 6\n\n1 0\n0 1\n2 2\n', '1 2 3\n4 5 6\n\n1 2 3\n4 5 6\n', '2\n\n-7\n']
task('p07', 2, 'Read two integer matrices from standard input, separated by one empty line; each row is a line of numbers separated by spaces. Print their product in the same format. If the shapes do not fit print `cannot multiply RxC by RxC` (rows x columns of both).', [case(p07(t), t) for t in s])

s = '3+4*2\n(3+4)*2\n-5+2\n2*(3-(4-6))/3\n7/0\n2*\n10 / 4\n--3\n1 2\n(1\n'
task('p08', 3, 'A calculator. Read lines from standard input; each holds an integer expression with `+ - * /`, unary minus, parentheses and optional spaces. For each line print the value (`/` truncates toward zero). Print `error: division by zero` for a division by zero and `error: syntax` for a malformed line, then go on with the next line. Values fit in 64 bits. Use an error type with these two cases and functions that fail with it.',
  [case('11\n14\n-3\n3\nerror: division by zero\nerror: syntax\n2\n3\nerror: syntax\nerror: syntax\n', s), case('-6\n1\nerror: syntax\n', '-(2*3)\n8/ (4+4)\n*3\n')], check=[('has', 'fails')])

def p09(t):
    ls = t.split('\n'); cap = int(ls[0]); c = collections.OrderedDict(); o = []
    for l in ls[1:]:
        w = l.split()
        if not w: continue
        if w[0] == 'get':
            if w[1] in c: c.move_to_end(w[1]); o.append(c[w[1]])
            else: o.append('-')
        else:
            if w[1] in c: c.move_to_end(w[1])
            c[w[1]] = w[2]
            if len(c) > cap: o.append('evict ' + c.popitem(last=False)[0])
    return ''.join(x + '\n' for x in o)
s = ['2\nput a 1\nput b 2\nget a\nput c 3\nget b\nget a\nget c\nput a 9\nget a\n', '3\n' + ''.join(R.choice(['get %s\n', 'put %s 7%d\n']).replace('%s', R.choice('abcdef')).replace('%d', str(i)) for i in range(80))]
task('p09', 3, 'An LRU cache. The first line of standard input is the capacity. Each further line is `put KEY VALUE` or `get KEY`. `get` prints the value or `-`; both commands make the key the most recently used. When a `put` makes the cache hold more keys than the capacity, drop the least recently used key and print `evict KEY`. Put the cache in a struct of its own with methods.', [case(p09(t), t) for t in s], check=[('has', 'struct'), ('has', 'impl')])

s = 'circle 1.5\nrect 2 3.5\ntriangle 3 4 5\ncircle 0.5\nrect 7 1\n'
def p10(t):
    o = []
    for l in t.splitlines():
        k, *v = l.split(); v = list(map(float, v))
        a = math.pi * v[0]**2 if k == 'circle' else v[0]*v[1] if k == 'rect' else math.sqrt((h := sum(v)/2)*(h-v[0])*(h-v[1])*(h-v[2]))
        o.append((a, k))
    return ''.join(f'{k} {a:.3f}\n' for a, k in sorted(o)) + f'sum {sum(a for a, _ in o):.3f}\n'
task('p10', 3, 'Read shapes from standard input, one per line: `circle R`, `rect W H`, `triangle A B C` (side lengths). Print them ordered by area ascending as `KIND AREA` with three decimals, then `sum AREA`. Define a trait `Shape` with a method that gives the area, one struct per kind of shape that implements it, and an enum over the three.', [case(p10(s), s), case(p10('rect 1 1\n'), 'rect 1 1\n')], check=[('has', 'trait'), ('has', 'enum')])

j1 = {"users": [{"name": "Ann", "age": 41, "tags": ["a", "b"]}, {"name": "Böb \"B\"", "age": 19, "tags": []}, {"name": "Cy", "age": 33, "tags": ["b"]}]}
task('p11', 3, 'The first argument is the path of a JSON file of the form `{"users": [{"name": "Ann", "age": 41, "tags": ["a", "b"]}, ..]}`. Print the names of the users that are at least 30 years old, one per line in file order, then one line of JSON: an object that maps every tag to the number of users with it, keys in alphabetical order, no spaces: `{"a":1,"b":2}`. Use the JSON support of the standard library to read the file.',
  [case('Ann\nCy\n{"a":1,"b":2}\n', args=['u.json']), case('{}\n', args=['v.json'])], fixtures={'u.json': json.dumps(j1, ensure_ascii=False, indent=1), 'v.json': '{"users": [{"name": "Kid", "age": 3, "tags": []}]}'}, check=[('has', 'json')])

def p12(t):
    ls = t.split('\n'); a, b = ls[0].split(); g = {}
    for l in ls[1:]:
        if l.strip():
            x, y, w = l.split(); g.setdefault(x, []).append((y, int(w))); g.setdefault(y, []).append((x, int(w)))
    q = [(0, [a])]; seen = set()
    while q:
        d, p = heapq.heappop(q)
        if p[-1] in seen: continue
        seen.add(p[-1])
        if p[-1] == b: return f'{d}: {" ".join(p)}\n'
        for y, w in g.get(p[-1], []): heapq.heappush(q, (d + w, p + [y]))
    return 'no path\n'
s = ['A E\nA B 4\nA C 1\nC B 2\nB D 1\nC D 5\nD E 3\n', 'X Y\nX Z 1\nQ Y 1\n', 'n0 n19\n' + ''.join(f'n{i} n{i+1} {10+i*i%7}\nn{i} n{(i*7+3)%20} {31+i}\n' for i in range(19))]
task('p12', 4, 'Shortest path. The first line of standard input is `START GOAL`; every further line is an undirected edge `NODE NODE LENGTH` with a positive integer length. Print `TOTAL: NODE NODE ..`, the total length and the nodes of the shortest path (it is unique in all tests), or `no path`. It must be fast for large graphs: use a priority queue.', [case(p12(t), t) for t in s])

def p13(n, t):
    g = [list(r) for r in t.splitlines()]; h, w = len(g), len(g[0])
    for _ in range(n):
        g = [['#' if (c := sum(g[(y+a) % h][(x+b) % w] == '#' for a in (-1,0,1) for b in (-1,0,1) if a or b)) == 3 or c == 2 and g[y][x] == '#' else '.' for x in range(w)] for y in range(h)]
    return ''.join(''.join(r) + '\n' for r in g)
gl = '.#......\n..#.....\n###.....\n........\n........\n........\n'
task('p13', 2, "Conway's Game of Life on a torus (edges wrap around). The argument is the number of generations; standard input is the grid, `#` for live and `.` for dead cells, all lines equally long. Print the grid after that many generations.", [case(p13(n, gl), gl, [str(n)]) for n in (0, 1, 4, 30)])

task('p14', 4, 'Define a service `Rates` with one method `rate(currency: str) -> f64` that fails with an error when the currency is unknown. Write `fn convert(cents: i64, from: str, to: str) -> i64` that uses the service (rates are the value of one unit in euro; round to the nearest cent). Provide a handler in `main` with EUR = 1.0, USD = 0.8, GBP = 1.25. The arguments are CENTS FROM TO; print the result, or `unknown currency X` to standard error with exit status 1. Also write a `test` block that uses a different handler of the same service, with other rates; `dream test` must pass.',
  [case('80\n', args=['100', 'USD', 'EUR']), case('156\n', args=['100', 'GBP', 'USD']), case('', args=['5', 'EUR', 'XYZ'], exit=1, err='unknown currency XYZ')], check=[('has', 'service Rates'), ('has', 'provide Rates'), ('tests', 1)])

s1 = '# main\nname = demo\n\n[server]\nport = 8080\nhost = localhost\n[paths]\nroot = /srv/x = y\n'
task('p15', 3, 'Read an INI file from the path in the first argument. Lines are `[section]`, `key = value` (split at the first `=`, trim both), comments starting with `#`, or empty. Print every setting as `section.key=value` in file order (just `key=value` before the first section). For a bad line stop: print nothing to standard output, `FILE:LINE: message` to standard error and exit with status 1. The messages are `missing ]`, `missing =` and `duplicate key KEY` (same key twice in one section).',
  [case('name=demo\nserver.port=8080\nserver.host=localhost\npaths.root=/srv/x = y\n', args=['a.ini']), case('', args=['b.ini'], exit=1, err='b.ini:3: missing ='), case('', args=['c.ini'], exit=1, err='c.ini:2: missing ]'), case('', args=['d.ini'], exit=1, err='d.ini:4: duplicate key k')],
  fixtures={'a.ini': s1, 'b.ini': 'a = 1\n[x]\nfoo\n', 'c.ini': 'a=1\n[x\n', 'd.ini': 'k=0\n[x]\nk = 1\nk = 2\n'})

s = ['1 3 5 7 9 11\n7\n', '1 3 5\n4\n', '\n4\n', '2 2 2 3\n3\n']
task('p16', 4, 'Write `fn search(xs: [i64], key: i64) -> Option<usize>`, a binary search with these contracts, exactly:\n```\n    requires sorted(xs)\n    ensures result is Some(i) implies xs[i] == key\n    ensures result is None implies forall k in 0..xs.len: xs[k] != key\n```\nThe compiler has to prove them (no `assume`). The program reads two lines from standard input: the numbers in ascending order, and the key. It prints `found at I` or `not found`.',
  [case('found at 3\n', s[0]), case('not found\n', s[1]), case('not found\n', s[2]), case('found at 3\n', s[3])], check=[('has', 'requires sorted(xs)'), ('has', 'ensures result is None implies forall k in 0..xs.len: xs[k] != key'), ('lacks', 'assume')])

task('p17', 3, 'The arguments are N and T. Count the primes below N by trial division, spreading the work over the CPU cores with the parallel loops of the standard library, and print `primes: COUNT`. Then print the last T primes below N in ascending order on one line, separated by spaces.',
  [case('primes: 25\n83 89 97\n', args=['100', '3']), case('primes: 17984\n199967 199999\n', args=['200000', '2'])], check=[('has', 'par_')])

def p18(a, k):
    o = []; n = a
    while True:
        o.append(n)
        if n == 1: break
        n = n // 2 if n % 2 == 0 else 3 * n + 1
    e = [x for x in o if x % 2 == 0]
    return ' '.join(map(str, o[:k])) + f'\nsteps {len(o)-1}\npeak {max(o)}\nodd squares {sum(1 for x in o if x % 2 and x % 3 == 0)}\n'
task('p18', 3, 'Write a generator (a function that returns `Iter<u64>` and yields lazily) for the Collatz sequence of a number: n, then n/2 for even or 3n+1 for odd n, ending with 1. The arguments are N and K. Using only that generator and iterator methods, print the first K elements separated by spaces; `steps S` (elements after the first); `peak P` (largest element); `odd squares Q` where Q counts the elements that are odd multiples of 3.',
  [case(p18(6, 4), args=['6', '4']), case(p18(27, 5), args=['27', '5']), case(p18(1, 9), args=['1', '9'])], check=[('has', 'yield')])

p1 = 'push 5\nstore n\npush 1\nstore r\nlabel top\nload n\njz end\nload r\nload n\nmul\nstore r\nload n\npush 1\nsub\nstore n\njmp top\nlabel end\nload r\nprint\n'
task('p19', 4, 'An interpreter for a stack machine. The first argument is the path of a program with one instruction per line: `push N`, `pop`, `add`, `sub`, `mul`, `div` (on the top two values: second op top), `dup`, `swap`, `print` (pops and prints), `store NAME`, `load NAME` (variables start as 0), `label NAME`, `jmp NAME`, `jz NAME` (pops, jumps if zero). It ends after the last line. Errors stop the program with exit status 1 and a message on standard error: `line L: stack underflow`, `line L: division by zero`, `line L: unknown instruction X`, `line L: no label X`. Unknown instructions and missing labels are reported before anything runs.',
  [case('120\n', args=['fact.txt']), case('7\n', args=['under.txt'], exit=1, err='line 3: stack underflow'), case('', args=['bad.txt'], exit=1, err='line 3: unknown instruction foo'), case('', args=['nolabel.txt'], exit=1, err='line 2: no label out'), case('-3\n', args=['div.txt'], exit=1, err='line 7: division by zero')],
  fixtures={'fact.txt': p1, 'under.txt': 'push 7\nprint\nadd\n', 'bad.txt': 'push 1\nprint\nfoo\n', 'nolabel.txt': 'push 0\njz out\n', 'div.txt': 'push -7\npush 2\ndiv\nprint\npush 1\npush 0\ndiv\n'})

def p20(w, t):
    o = []
    for p in t.split('\n\n'):
        o.append('\n'.join(textwrap.wrap(' '.join(p.split()), w, break_long_words=False, break_on_hyphens=False)))
    return '\n\n'.join(o) + '\n'
tx = 'The quick brown fox jumps over the lazy dog and runs\naway from   it.\n\nA second paragraph, with averyveryverylongwordindeed inside.'
task('p20', 2, 'Wrap text. The argument is a width; standard input is text whose paragraphs are separated by one empty line. Fill each paragraph: words separated by single spaces, as many per line as fit in the width; a longer word gets a line of its own. Separate paragraphs by one empty line and end with a newline.', [case(p20(w, tx), tx, [str(w)]) for w in (20, 11, 60)])

def sud(g):
    g = [list(map(int, r)) for r in g]
    def ok(y, x, v): return all(g[y][k] != v and g[k][x] != v and g[y//3*3+k//3][x//3*3+k%3] != v for k in range(9))
    def go(i):
        while i < 81 and g[i//9][i%9]: i += 1
        if i == 81: return True
        for v in range(1, 10):
            if ok(i//9, i%9, v):
                g[i//9][i%9] = v
                if go(i+1): return True
                g[i//9][i%9] = 0
        return False
    return ''.join(''.join(map(str, r)) + '\n' for r in g) if go(0) else 'no solution\n'
q = '530070000\n600195000\n098000060\n800060003\n400803001\n700020006\n060000280\n000419005\n000080079\n'
q2 = '550070000\n' + q[10:]
task('p21', 3, 'A sudoku solver. Standard input is 9 lines of 9 digits, 0 for an empty cell. Print the solved grid in the same format (it is unique), or `no solution`. The given digits may already contradict each other.', [case(sud(q.split()), q), case('no solution\n', q2)])

task('p22', 3, 'Print N! for the N in the first argument, exactly, for any N up to 2000 (use your own big number, a vector of digits or limbs). On a second line print the sum of its digits.', [case(f'{math.factorial(n)}\n{sum(map(int, str(math.factorial(n))))}\n', args=[str(n)]) for n in (0, 5, 25, 300, 1500)])

ga = 'alpha\nBeta\ngamma beta\ndelta\n'; gb = 'nothing\nbeta max\n'
task('p23', 3, 'A small grep: `[-i] [-n] [-v] [-c] PATTERN FILE..`. Print the lines that contain the pattern (plain text). `-i` ignores ASCII case, `-n` puts the line number and `:` in front, `-v` prints the lines that do not match, `-c` prints only the number of matching lines per file. With several files each output line starts with `FILE:`. Options may come in any order before the pattern. Exit status: 0 if any line was selected, 1 if none, 2 with a message on standard error if a file cannot be read (after handling the other files).',
  [case('gamma beta\n', args=['beta', 'a.txt']), case('2:Beta\n3:gamma beta\n', args=['-n', '-i', 'beta', 'a.txt']), case('a.txt:1:alpha\na.txt:2:Beta\na.txt:4:delta\nb.txt:1:nothing\n', args=['-v', '-n', 'beta', 'a.txt', 'b.txt']), case('a.txt:2\nb.txt:1\n', args=['-c', '-i', 'BETA', 'a.txt', 'b.txt']), case('', args=['zzz', 'a.txt'], exit=1), case('b.txt:beta max\n', args=['max', 'no.txt', 'b.txt'], exit=2)], fixtures={'a.txt': ga, 'b.txt': gb})

def huff(t):
    c = collections.Counter(t.encode()); h = [(n, [b]) for b, n in c.items()]; tot = 0
    q = sorted(c.values())
    if len(q) == 1: return q[0]
    heapq.heapify(q)
    while len(q) > 1: a = heapq.heappop(q) + heapq.heappop(q); tot += a; heapq.heappush(q, a)
    return tot
s = ['abracadabra', 'aaaa', 'the quick brown fox jumps over the lazy dog\n' * 30]
task('p24', 4, 'Huffman coding of the bytes of standard input (not empty). Build a Huffman code, encode the input into a bit string, decode it again and compare. Print `bytes B`, `bits N` (length of the encoded data; a single distinct byte takes one bit per occurrence) and `ok` if decoding gave back the input. The tree must be stored without recursion in types: nodes in a vector, linked by index.', [case(f'bytes {len(t)}\nbits {huff(t)}\nok\n', t) for t in s])

s = '1,ann,250\n2,bob,100\nx,ann,3\n3,ann,-50\n4,cy\n'
task('d25', 2, 'The file `main.dream` was written by someone who does not know Dream; it is mostly Rust. Turn it into a correct Dream program that does what the author meant: read orders `ID,CUSTOMER,CENTS` from standard input, print the sum per customer in alphabetical order as `NAME: CENTS`, then `total T from N orders, B bad`.', [case('ann: 200\nbob: 100\ntotal 300 from 3 orders, 2 bad\n', s), case('total 0 from 0 orders, 0 bad\n', '')], files={'main.dream': start('d_syntax.dream')})

def mines(t):
    g = t.split(); h, w = len(g), len(g[0])
    return ''.join(''.join('*' if g[y][x] == '*' else str(sum(0 <= y+a < h and 0 <= x+b < w and g[y+a][x+b] == '*' for a in (-1,0,1) for b in (-1,0,1))) for x in range(w)) + '\n' for y in range(h))
s = ['*..\n...\n.*.\n', '**\n**\n', '.*..*\n....*\n*....\n']
task('d26', 2, 'The program `main.dream` prints a minesweeper field from standard input with the number of neighbouring mines (`*`) in every free cell. It panics, and there may be more than one mistake. Fix it.', [case(mines(t), t) for t in s], files={'main.dream': start('d_panic.dream')})

def spans(t):
    x = sorted(tuple(map(int, l.split())) for l in t.splitlines() if len(l.split()) == 2 and all(k.lstrip('-').isdigit() for k in l.split())); o = []
    for a, b in x:
        if o and a <= o[-1][1]: o[-1][1] = max(o[-1][1], b)
        else: o.append([a, b])
    return ''.join(f'{a}..{b}\n' for a, b in o) + f'covered {sum(b-a for a, b in o)}\n'
s = ['5 8\n1 3\n2 4\n8 9\n', '0 10\n2 3\n4 5\n20 21\n', '9 10\n3 4\n1 2\n5 6\nx 3\n', '-5 5\n-9 -7\n']
task('d27', 3, 'The program `main.dream` reads spans `FROM TO` from standard input, merges the ones that overlap or touch, prints them in ascending order as `FROM..TO` and then the total length covered. Its results are wrong. Example: for the lines `0 10`, `2 3`, `10 12`, `30 31` it should print `0..12`, `30..31`, `covered 13`. Find and fix all mistakes.', [case(spans(t), t) for t in s], files={'main.dream': start('d_wrong.dream')})

task('d28', 4, 'The program `main.dream` does not compile: its author ignored the ownership and effect rules of Dream. Make it work with as few changes as possible; keep the functions, their names and what they do. For each line `TITLE TAG TAG ..` of standard input it prints `TITLE [NUMBER OF TAGS]`, then `longest: TITLE` (the first one with the longest title), then the log.',
  [case('milk [2]\nbutter [0]\negg [1]\nlongest: butter\nadded milk\nadded butter\nadded egg\n', 'milk cold white\nbutter\negg fresh\n'), case('a [0]\nlongest: a\nadded a\n', 'a\n')], files={'main.dream': start('d_owner.dream')}, check=[('has', 'fn describe'), ('has', 'fn longest'), ('has', 'fn read_note'), ('has', 'fn add')])

s = ['1 3 5 7\n4\n'.replace('\n4', ' 4'), '5', '1 2 2 2 3 2', '1 2 3 9', '4 3']
def pos(t): n = list(map(int, t.split())); k = n.pop(); return f'{sum(x < k for x in n)}\n'
task('d29', 4, 'The compiler cannot prove the contracts of `position` in `main.dream`: the code is wrong (it also misses what the proof needs). Fix the function. The four lines with its `requires` and `ensures` must stay exactly as they are, and `assume` is not allowed. The program reads numbers from standard input; the last one is the key, the others get sorted, and it prints how many of them are smaller than the key.', [case(pos(t), t) for t in s], files={'main.dream': start('d_contract.dream')}, check=[('has', 'ensures forall i in 0..result: xs[i] < key'), ('has', 'ensures forall i in result..xs.len: xs[i] >= key'), ('has', 'ensures result <= xs.len'), ('has', 'requires sorted(xs)'), ('lacks', 'assume')])

task('d30', 3, 'The program `main.dream` does not compile: nobody declared what the functions need and how they fail. Fix it. It takes the path of a config file. When a key is missing, `workers` falls back to 4 (also when it is not a number); for the others it must print `missing KEY` or `bad number TEXT for KEY` to standard error and exit with status 1. Without an argument it prints `usage: FILE` to standard error and exits with status 1. A port that does not fit in 16 bits is a bad number.',
  [case('demo on port 80 with 4 workers\n', args=['ok.cfg']), case('x on port 9 with 2 workers\n', args=['full.cfg']), case('', args=['noport.cfg'], exit=1, err='missing port'), case('', args=['badport.cfg'], exit=1, err='bad number 8o for port'), case('', args=['bigport.cfg'], exit=1, err='bad number 70000 for port'), case('', args=['noname.cfg'], exit=1, err='missing name'), case('', exit=1, err='usage: FILE')],
  files={'main.dream': start('d_effects.dream')}, fixtures={'ok.cfg': 'port = 80\nname=demo\nworkers = many\n', 'full.cfg': 'workers=2\nport=9\nname= x\n', 'noport.cfg': 'name=a\n', 'badport.cfg': 'port=8o\nname=a\n', 'bigport.cfg': 'port=70000\nname=a\n', 'noname.cfg': 'port=1\n'})

s = [('open a 100\nopen b 50000000\ninterest 90\nundo\nmove a b 20\n', 'a 80\nb 50000020\n'), ('open a 5\nundo\nmove a zed 1\nopen b 7\nfoo\n', 'nothing to undo\nno account zed\nbad command: foo\na 5\nb 7\n'), ('open a 100\nmove a a 10\nopen b 10\nundo\nundo\nopen c 1\nmove c b 1\nundo\n', 'nothing to undo\na 100\nb 10\nc 1\n')]
task('d31', 4, 'The program `main.dream` handles bank commands from standard input: `open NAME CENTS`, `move FROM TO CENTS`, `interest PERCENT` (rounds toward zero), `undo` (takes back the last move or interest; accounts opened since then stay as they are). At the end it prints all accounts. Users report crashes and wrong amounts. It should cope with amounts in the 64-bit range, print `no account NAME` for an unknown account (and change nothing), and `nothing to undo` when there is nothing to undo. Find and fix all mistakes.', [case(o, i) for i, o in s], files={'main.dream': start('d_crash.dream')})

import hard_tasks
hard_tasks.tasks(task, case)
BYID = {t['id']: t for t in T}
if __name__ == '__main__':
    for t in T: print(t['id'], t['level'], len(t['cases']))
