import collections, concurrent.futures as cf, os, pathlib, random, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/release/dream'))
OLD = os.environ.get('OLD')
D = pathlib.Path(tempfile.gettempdir()) / 'callbacks'
CASES = 30
MODES = ([], ['-O'], ['--interp'])
CELLS = [('Ref<%s>', 'Ref.new(%s)', '%s.set(%s)', 'look(%s.get())', ''), ('Ref<%s>', 'Ref.new(%s)', '%s.set(%s)', 'look(%s.get())', ''), ('Ref<S<%s>>', 'Ref.new(S { v: %s })', '%s.v = %s', 'look(%s.v)', ''), ('Channel<%s>', 'chan(%s)', '%s.send(%s) else {}', '{ var r = 0usize; while %s.receive_now() is Some(g) { r = look(g) }; r }', 'Io'), ('[Ref<%s>]', '[Ref.new(%s)].to_vec().leak()', '%s[0].set(%s)', 'look(%s[0].get())', ''), ('Ref<Ref<%s>>', 'Ref.new(Ref.new(%s))', '%s.get().set(%s)', 'look(%s.get().get())', ''), ('Ref<Ref<%s>>', 'Ref.new(Ref.new(%s))', '%s.set(Ref.new(%s))', 'look(%s.get().get())', ''), ('Ref<%s?>', 'Ref.new(Some(%s))', '%s.set(Some(%s))', 'if %s.get() is Some(g) { look(g) } else { 0 }', ''), ('H<%s>', 'H { c: Ref.new(%s) }', '%s.c.set(%s)', 'look(%s.c.get())', ''), ('(Ref<%s>, usize)', '(Ref.new(%s), 1usize)', '%s.0.set(%s)', 'look(%s.0.get())', ''), ('Cells<S<%s>>', 'Cells.new(1, S { v: %s })', '%s.at(0).v = %s', 'look(%s.at(0).v)', ''), ('[Channel<%s>]', '[chan(%s)].to_vec().leak()', '%s[0].send(%s) else {}', '{ var r = 0usize; while %s[0].receive_now() is Some(g) { r = look(g) }; r }', 'Io')]
VIEWS = [('str', '"first"', 'text({n})', 'own[..]'), ('str', '"first"', 'text({n})', 'own[2..]'), ('[usize]', '&[1usize]', 'nums({n})', 'own[..]'), ('[usize]', '&[1usize]', 'nums({n})', 'own.as_slice()')]
FORMS = 'direct direct direct arg generic genfn field field fieldgen method trait trait traitcb traitcb any any service service iter calliter option listcb nested out pass sink sinkpair sinkfield alias tuplecb twice fails retopt'.split()
USES = 'at_once at_once let closure loop inner innerf branch match_ copy defer_ defer_ given yield_ yield_ for_ for_ ask ask matched through passon passon last each errdefer'.split()


def case(k, r):
    ct, mk, put, read, need = r.choice(CELLS)
    vt, init, make, view = r.choice(VIEWS)
    if vt == '[usize]':
        init = 'ONE[..]'
    C = ct % vt
    n = r.randrange(100, 900)
    kind = r.choice(['', '', 'mut ', 'move ', 'move ', 'static '])
    mode = r.choice(['', '', 'mut ', 'move ', 'move '])
    form = r.choice(FORMS)
    use = r.choice(USES)
    if kind == 'mut ':
        mode = 'mut '
    if kind == 'move ' and r.random() < 0.7:
        mode = 'move '
    if form in ('field', 'twice', 'fieldgen', 'method', 'traitcb', 'listcb', 'tuplecb', 'alias', 'sinkfield', 'option', 'retopt2') and r.random() < 0.95:
        kind = r.choice(['move ', 'move ', 'move ', 'static '])
    if kind == 'static ' and r.random() < 0.8:
        form = 'sinkpair' if form not in ('sinkpair',) else form
    if kind == 'mut ' and form not in ('field', 'twice', 'sinkfield'):
        kind = ''
        mode = 'mut '
    H = []
    P = f'c{k}_'
    needs = 'Alloc' + (', Io' if need else '')
    inn = r.random() < 0.35
    nf = ' needs ' + needs if (inn or need) and kind == 'move ' else ''

    def fr(of):
        x = r.random()
        return '' if x < 0.5 else f' from {of}' if x < 0.7 else f' from ({of}, Alloc)' if x < 0.85 else ' from Alloc' if x < 0.92 else f' from ()'
    F = lambda s, of='v': (lambda q: f'({s}){q}' if q else s)(fr(of))
    gen = ''
    V = vt
    cap = r.choice(['|| c', '|| c', '|| c', 'move || c', '|| { let d = c; d }', 'named'])
    call = 'f()'
    sigf = None
    pre = ''
    arg = cap
    dec = lambda t: f'{mode}f: {F(t)}'
    if form == 'direct':
        sigf = dec(f'{kind}fn() -> {C}{nf}')
    elif form == 'arg':
        sigf = dec(f'{kind}fn(usize) -> {C}{nf}')
        call = 'f(1)'
        arg = '|_| c'
    elif form == 'generic':
        gen = '<T: Copy>'
        V = 'T'
        sigf = dec(f'''{kind}fn() -> {ct % 'T'}{nf}''')
    elif form == 'genfn':
        gen = '<T: Copy>'
        V = 'T'
        sigf = dec(f'''{kind}fn(T) -> {ct % 'T'}{nf}''')
        call = 'f(v)'
        arg = '|_| c'
    elif form in ('field', 'twice'):
        H.append(f'struct {P}M {{ make: {kind}fn() -> {C}{nf} }}')
        sigf = f'''{mode}f: {P}M{fr('v')}'''
        call = r.choice(['f.make()', '(f.make)()'])
        arg = f'{P}M {{ make: {cap} }}'
        if form == 'twice':
            H.append(f'struct {P}N {{ m: {P}M }}')
            sigf = f'''{mode}f: {P}N{fr('v')}'''
            call = 'f.m.make()'
            arg = f'{P}N {{ m: {arg} }}'
    elif form == 'fieldgen':
        H.append(f'''struct {P}M<T: Copy> {{ make: {kind}fn() -> {ct % 'T'}{nf} }}''')
        gen = '<T: Copy>'
        V = 'T'
        sigf = f'''{mode}f: {P}M<T>{fr('v')}'''
        call = 'f.make()'
        arg = f'{P}M {{ make: {cap} }}'
    elif form == 'method':
        H.append(f'struct {P}M {{ make: {kind}fn() -> {C}{nf} }}')
        sigf = None
        call = 'self.make()'
        arg = f'{P}M {{ make: {cap} }}'
    elif form in ('trait', 'any'):
        H.append(f'trait {P}G {{ fn give(self) -> {C} from self }}\nstruct {P}K {{ g: {C} }}\nimpl {P}G for {P}K {{ fn give(self) -> {C} {{ self.g }} }}')
        if form == 'trait':
            gen = f'<M: {P}G>'
            sigf = f'''{mode}f: M{fr('v')}'''
        else:
            sigf = f'''{mode}f: any {P}G{fr('v')}'''
        call = 'f.give()'
        arg = f'{P}K {{ g: c }}'
    elif form == 'traitcb':
        H.append(f'trait {P}G {{ fn give(self) -> {C} from self }}\nstruct {P}K {{ make: {kind}fn() -> {C} }}\nimpl {P}G for {P}K {{ fn give(self) -> {C} {{ (self.make)() }} }}')
        gen = f'<M: {P}G>'
        sigf = f'''{mode}f: M{fr('v')}'''
        call = 'f.give()'
        arg = f'{P}K {{ make: {cap} }}'
    elif form == 'service':
        H.append(f'''service {P}G {{ fn give() -> {C}{r.choice(['', ' from self'])} }}\nstruct {P}K {{ g: {C} }}\nimpl {P}G for {P}K {{ fn give(self) -> {C} {{ self.g }} }}''')
        sigf = ''
        call = f'{P}G.give()'
        pre = f'provide {P}G = {P}K {{ g: c }}; '
        needs += f', {P}G'
        arg = ''
    elif form == 'iter':
        sigf = f'''{mode}f: Iter<{C}>{fr('v')}'''
        call = 'f.next()'
        arg = r.choice(['[c].into_iter()', 'once_%d(c)' % k])
        H.append(f'fn once_{k}(c: {C}) -> Iter<{C}> {{ yield c }}')
    elif form == 'calliter':
        sigf = dec(f'{kind}fn() -> Iter<{C}>{nf}')
        call = 'f()'
        H.append(f'fn once_{k}(c: {C}) -> Iter<{C}> {{ yield c }}')
        arg = f'|| once_{k}(c)'
    elif form == 'option':
        sigf = dec(f'({kind}fn() -> {C}{nf})?')
        call = 'f'
        arg = f'Some({cap})'
    elif form == 'listcb':
        sigf = dec(r.choice([f'[{kind}fn() -> {C}{nf}]', f'Vec<{kind}fn() -> {C}{nf}>']))
        call = 'f[0]()'
        arg = r.choice([f'[{cap}]', f'[{cap}].to_vec()', f'[{cap}][..]'])
    elif form == 'tuplecb':
        sigf = f'''{mode}f: (({kind}fn() -> {C}{nf}), usize){fr('v')}'''
        call = '(f.0)()'
        arg = f'({cap}, 1usize)'
    elif form == 'nested':
        sigf = dec(f'{kind}fn() -> move fn() -> {C}')
        call = 'f()()'
        arg = '|| (move || c)'
    elif form == 'out':
        sigf = dec(f'{kind}fn(mut {C}?){nf}')
        call = 'OUT'
        arg = '|mut a| { a = Some(c) }'
    elif form == 'pass':
        sigf = dec(f'{kind}fn(fn({C}){nf}){nf}')
        call = 'PASS'
        arg = '|g| g(c)'
    elif form == 'sink':
        sigf = dec(f'{kind}fn({vt}){nf}')
        call = 'SINK'
        arg = f'''|x| {{ {put % ('c', 'x')} }}'''
    elif form == 'sinkfield':
        H.append(f'struct {P}M {{ put: {kind}fn({vt}){nf} }}')
        sigf = f'''{mode}f: {P}M{fr('v')}'''
        call = 'SINKF'
        arg = f'''{P}M {{ put: |x| {{ {put % ('c', 'x')} }} }}'''
    elif form == 'sinkpair':
        sigf = f'''q: {C}{fr('v')}, ''' + dec(f'{kind}fn({C}, {vt}){nf}')
        call = 'SINKP'
        arg = f'''c, |q, x| {{ {put % ('q', 'x')} }}'''
    if form == 'sinkpair' and kind == 'static ':
        H.append(f'''fn {P}st(q: {C}{r.choice(['', ' from x'])}, x: {vt}) {{ {put % ('q', 'x')} }}''')
        arg = f'c, {P}st'
    elif form == 'alias':
        H.append(f'type {P}T = {kind}fn() -> {C}{nf}')
        sigf = f'''{mode}f: {P}T{fr('v')}'''
    elif form == 'fails':
        H.append(f'struct {P}E {{}}')
        sigf = dec(f'{kind}fn() -> {C}{nf} fails {P}E')
        call = f'(f() else {{ return }})'
    elif form == 'retopt':
        sigf = dec(f'{kind}fn() -> {C}?{nf}')
        call = '(f() else { return })'
        arg = '|| Some(c)'
    if kind == 'move ' and form != 'sinkpair':
        arg = re.sub('(?<!move )(?<![\\w|])(\\|\\w*( \\w+)*(, \\w+)*\\|)(?= )', 'move \\1', arg, count=1)
    st = lambda e, v='v': put % (e, v)
    if call == 'OUT':
        body = f'''var a: {C}? = None; f(mut a); if a is Some(p) {{ {st('p')} }}'''
    elif call == 'PASS':
        body = f'''f(|p| {{ {st('p')} }})'''
    elif call == 'SINK':
        body = 'f(v)'
    elif call == 'SINKF':
        body = 'f.put(v)'
    elif call == 'SINKP':
        body = 'f(q, v)'
    elif form == 'iter' or form == 'calliter':
        body = f'''for p in {('f' if form == 'iter' else 'f()')} {{ {st('p')} }}'''
    elif form == 'option':
        body = f'''if f is Some(g) {{ {st('g()')} }}'''
    else:
        body = {'at_once': st(call), 'let': f'''let p = {call}; {st('p')}''', 'closure': f'let g = || {{ {st(call)} }}; g()', 'loop': f'for i in 0..2usize {{ if i == 1 {{ {st(call)} }} }}', 'inner': f'{P}in({call}, v)', 'innerf': f'{P}in({call}, v)', 'branch': f'if look_len() > 0 {{ {st(call)} }}', 'match_': f'match look_len() {{ 0 => {{}}, _ => {{ {st(call)} }} }}', 'copy': f'''let w = v; let p = {call}; let q = p; {st('q', 'w')}''', 'defer_': f'defer {{ {st(call)} }}', 'given': f'''let all = [{call}]; {st('all[0]')}''', 'yield_': f'yield 1usize; {st(call)}; yield 2usize', 'for_': f'for i in [1usize, 2] {{ if i == 2 {{ {st(call)} }} }}', 'ask': f'{P}may(1)?; {st(call)}; {P}may(2)?', 'matched': f'''match {call} {{ q => {{ {st('q')} }} }}''', 'through': f'''let q = {P}id({call}); {st('q')}''', 'passon': f'{st(call)}', 'last': f'''let w = Some(v); if w is Some(x) {{ {st(call, 'x')} }}''', 'each': f'[1usize].each(|_| {{ {st(call)} }})', 'errdefer': f'defer {{ if look_len() > 0 {{ {st(call)} }} }}; {P}may(1)?'}[use]
        if use == 'through':
            H.append(f'fn {P}id<Q>(move q: Q) -> Q {{ q }}')
        if use in ('inner', 'innerf'):
            g2 = '<T: Copy>' if V == 'T' else ''
            H.append(f'''fn {P}in{g2}(p: {(ct % V if V == 'T' else C)}{fr('v')}, v: {V}) needs {'Alloc' + (', Io' if need else '')} {{ {st('p')} }}''')
    vp = f'v: {V}' + (' from f' if r.random() < 0.05 and sigf else '')
    used = use if call not in ('OUT', 'PASS', 'SINK', 'SINKF', 'SINKP') and form not in ('iter', 'calliter', 'option') else 'ask' if use == 'ask' else 'yield_' if use == 'yield_' else 'defer_' if use == 'defer_' else 'plain'
    if used == 'plain':
        pass
    elif used != use or call in ('OUT', 'PASS', 'SINK', 'SINKF', 'SINKP') or form in ('iter', 'calliter', 'option'):
        body = {'ask': f'{P}may(1)?; {body}; {P}may(2)?', 'yield_': f'yield 1usize; {body}; yield 2usize', 'defer_': f'defer {{ {body} }}'}[used]
    result = ''
    around = lambda t: t
    if used in ('ask', 'errdefer'):
        H.append(f'struct {P}Bad {{}}\nfn {P}may(n: usize) fails {P}Bad {{ if n == 7 {{ fail {P}Bad {{}} }} }}')
        result = f' fails {P}Bad'
        around = lambda t: t + ' else {}'
    elif used == 'yield_':
        result = ' -> Iter<usize>'
        around = lambda t: f'for _ in {t} {{}}'
    nd = result + ' needs ' + needs
    if form == 'method':
        ms = {'': 'self', 'mut ': 'mut self', 'move ': 'move self'}[mode]
        H.append(f'impl {P}M {{ fn put({ms}, {vp}){nd} {{ {body} }} }}')
        target = lambda a, v: f'let h = {a}; ' + around(f'h.put({v})') if mode != 'mut ' else f'var h = {a}; ' + around(f'h.put({v})')
    else:
        ps = [x for x in (sigf, vp) if x]
        swap = r.random() < 0.4
        sg = ', '.join(reversed(ps) if swap else ps)
        H.append(f'fn {P}put{gen}({sg}){nd} {{ {body} }}')
        if use == 'passon' and sigf and (form != 'sinkpair'):
            H[-1] = H[-1].replace(f'{P}put', f'{P}deep', 1)
            again = ', '.join((x for x in (reversed(['f' if mode == '' else mode + 'f', 'v']) if swap else ['f' if mode == '' else mode + 'f', 'v'])))
            top = sg if r.random() < 0.5 else re.sub(' from (\\([^()]*\\)|\\w+)', '', sg)
            H.append(f'fn {P}put{gen}({top}){nd} {{ ' + (f'for i in {P}deep({again}) {{ yield i }}' if used == 'yield_' else f'{P}deep({again})' + ('?' if result else '')) + ' }')
        aw = mode if r.random() < 0.8 else ''

        def target(a, v):
            pr = ''
            if a and mode == 'mut ' and (form != 'sinkpair') and re.match('(move )?\\|', a):
                a = 'mut ' + a
            elif a and aw and (form != 'sinkpair') and (not re.match('(move )?\\|', a)):
                if mode == 'mut ':
                    pr = f'var h = {a}; '
                    a = 'mut h'
                elif mode == 'move ' and re.fullmatch('\\w+', a):
                    a = 'move ' + a
            xs = [x for x in (a, v) if x]
            return pr + around(f'''{P}put({', '.join(reversed(xs) if swap else xs)})''')
    named = ''
    if 'named' in arg:
        named = f'let given = || c; '
        arg = arg.replace('named', 'given')
    death = r.choice(['block', 'block', 'arena', 'turn', 'again', 'fn'])
    mv = make.format(n=n)
    t = named + pre + target(arg, view)
    if death == 'block':
        go = f'{{ let own = {mv}; {t} }}'
    elif death == 'arena':
        go = f'{{ provide Alloc = Arena.new(1000); let own = {mv}; {t} }}'
    elif death == 'turn':
        go = f'for i in 0..1usize {{ let own = {mv}; {t} }}'
    elif death == 'again':
        go = f'var own = {mv}; {t}; own = {make.format(n=1)}'
    else:
        H.append(f'''fn {P}go(c: {C}) needs {'Alloc' + (', Io' if need else '')} {{ let own = {mv}; {t} }}''')
        go = f'{P}go(c)'
    right = r.random() < 0.12
    if right:
        death = 'right'
        H = [h for h in H if f'{P}go(' not in h]
    if right:
        H.append(f'''fn {P}show(own: {vt}) -> usize needs Alloc, Io {{ let c = {mk % init}; {t.replace('own.as_slice()', 'own[..]')}; churn(); {read % 'c'} }}''')
        H.append(f'fn {P}case() -> usize needs Alloc, Io {{ let own = {mv}; {P}show(own[..]) }}')
    else:
        H.append(f'''fn {P}case() -> usize needs Alloc, Io {{ let c = {mk % init}; {go}; churn(); {read % 'c'} }}''')
    want = f'''look({view.replace('own', 'own')})'''
    H.append(f'fn {P}want() -> usize needs Alloc {{ let own = {mv}; {want} }}')
    tag = (form, kind.strip() or 'fn', mode.strip() or 'read', ct, vt, use if used == use or (used == 'plain' and use == 'passon') else used, death, 'from' if ' from ' in ' '.join((h for h in H if 'put' in h)) else '-')
    return ('\n'.join(H), tag, right)
HEAD = 'use std.alloc.{Arena, Heap}\nuse std.refs.{Cells, Ref}\nuse std.task.{Channel, TaskIo}\nstruct S<T> { v: T }\nstruct H<T> { c: Ref<T> }\nconst ONE: [usize; 1] = [1]\ntrait Look { fn sum(self) -> usize }\nimpl Look for str { fn sum(self) -> usize { var t = 7usize; for b in self.bytes() { t = t *% 31 +% b as usize }; t % 100000 } }\nimpl Look for [usize] { fn sum(self) -> usize { var t = 7usize; for b in self { t = t *% 31 +% b }; t % 100000 } }\nfn look<T: Look>(t: T) -> usize { t.sum() }\nfn look_len() -> usize { 1 }\nfn text(n: usize) -> String needs Alloc { "a text that is number {n}" }\nfn nums(n: usize) -> Vec<usize> needs Alloc { [n, n + 1, n + 2, n + 3].to_vec() }\nfn chan<T>(first: T) -> Channel<T> needs Alloc { _ = first; Channel.new(4) }\nfn churn() needs Alloc { var all: Vec<String> = []; var more: Vec<Vec<usize>> = []; for i in 0..6usize { all.push("zzzzzzzzzzzzzzzzzzzzz{i}{i}{i}"); more.push([i, 9, 9, 9].to_vec()) }; if all.len + more.len == 5 { churn() } }\n'


def program(cases, which):
    out = [HEAD]
    at = []
    line = HEAD.count('\n')
    for k in which:
        s = cases[k][0] + '\n'
        at.append((line + 1, line + s.count('\n'), k))
        out.append(s)
        line += s.count('\n')
    out.append('fn main() needs Out {\n    provide Alloc = Heap {}\n    provide Io = TaskIo.with_fake_time()\n' + ''.join((f'    Out.println("{k} {{c{k}_case()}} {{c{k}_want()}}")\n' for k in which)) + '}\n')
    return (''.join(out), at)


def sift(dream, cases, which, path):
    left = list(which)
    why = {}
    for _ in range(60):
        if not left:
            break
        s, at = program(cases, left)
        path.write_text(s)
        x = subprocess.run([dream, 'check', '--no-cache', '-j1', str(path)], capture_output=True, text=True, timeout=120)
        e = x.stderr + x.stdout
        if x.returncode == 0:
            break
        bad = {}
        for m in re.finditer('^\\S+?\\.dream:(\\d+):\\d+: error (E\\d+): ([^\\n]*)', e, re.M):
            l = int(m[1])
            k = next((k for a, b, k in at if a <= l <= b), None)
            if k is not None:
                bad.setdefault(k, (m[2], m[3]))
        if not bad:
            for k in left:
                why[k] = ('????', e[:300])
            left = []
            break
        why.update(bad)
        left = [k for k in left if k not in bad]
    return (left, why)


def run(dream, cases, which, path):
    s, _ = program(cases, which)
    path.write_text(s)
    res = {}
    for mode in MODES:
        x = subprocess.run([dream, 'run', *mode, str(path)], capture_output=True, text=True, timeout=120)
        seen = {int(p[0]): p[1] == p[2] for p in map(str.split, x.stdout.split('\n')) if len(p) == 3}
        res = {k: res.get(k, True) and good for k, good in seen.items() if mode == MODES[0] or k in res}
    if len(which) > 1:
        for k in which:
            if k not in res:
                res.update(run(dream, cases, [k], path))
    elif which[0] not in res:
        res[which[0]] = False
    return res


def cases_of(seed):
    r = random.Random(seed)
    return [case(k, r) for k in range(CASES)]


def judge(seed):
    cases = cases_of(seed)
    new, old = (D / f'{seed}n.dream', D / f'{seed}o.dream')
    try:
        left, why = sift(NEW, cases, range(CASES), new)
        right = run(NEW, cases, left, new) if left else {}
        asked = left + [k for k in why if why[k][0].startswith('E05') and cases[k][2]]
        accepted, refused = sift(OLD, cases, asked, old) if OLD else ([], {})
    except (OSError, subprocess.SubprocessError) as e:
        return (seed, cases, None, repr(e)[:300], None, None, None)
    for f in (new, old):
        f.unlink(missing_ok=True)
    return (seed, cases, left, why, right, accepted, refused)


def show(seed, k):
    cases = cases_of(seed)
    path = D / f'{seed}_{k}.dream'
    path.write_text(program(cases, [k])[0])
    print(path)
    print(cases[k][0])
    for dream in filter(None, (OLD, NEW)):
        x = subprocess.run([dream, 'run', str(path)], capture_output=True, text=True)
        print(dream, (x.stdout or x.stderr)[:400].strip())


def main():
    name = pathlib.Path(sys.argv[0]).name
    if len(sys.argv) < 3:
        sys.exit(f'usage: {name} FIRST_SEED COUNT [JOBS], or {name} show SEED CASE')
    D.mkdir(parents=True, exist_ok=True)
    if sys.argv[1] == 'show':
        return show(int(sys.argv[2]), int(sys.argv[3]))
    first, count = (int(sys.argv[1]), int(sys.argv[2]))
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with cf.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count)))
    how = collections.Counter()
    invalid = collections.Counter()
    wrong = collections.defaultdict(list)
    for seed, cases, left, why, right, accepted, refused in results:
        if left is None:
            how['failed'] += 1
            print('failed', seed, why)
            continue
        for k, (code, said) in why.items():
            if not code.startswith('E05'):
                how['no program'] += 1
                invalid[code, cases[k][1][0], said[:80]] += 1
            elif cases[k][2]:
                how['right one refused only now' if k in accepted else 'right one refused'] += 1
            else:
                how['refused'] += 1
        for k in left:
            if right.get(k):
                how['agreed' if cases[k][2] else 'agreed by luck'] += 1
                continue
            before = 'refused before' if k in refused else 'accepted before too' if OLD else 'accepted'
            how['WRONG, ' + before] += 1
            tag = cases[k][1]
            wrong[before, tag[0], tag[1], tag[-1]].append((seed, k, *tag[2:-1]))
    print(dict(how))
    if os.environ.get('INVALID'):
        for k, n in invalid.most_common(40):
            print(n, *k)
    for k, all_ in sorted(wrong.items(), key=lambda x: -len(x[1])):
        print(len(all_), *k)
        for x in all_[:4]:
            print('   ', *x)
    sys.exit(bool(wrong))
if __name__ == '__main__':
    main()
