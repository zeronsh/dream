import os

import shared_out

TAKEN = float(os.environ.get('TAKEN_SHARE') or 0.35)
HEAD = '''use counting.{Counting, ledger}
use std.cores.Cores
use std.task.{Cancelled, Task, TaskIo}
use std.time.{millis, seconds}
enum Stop { Early }
struct Item { name: String, all: Vec<String>, n: usize }
struct Holds<F> { f: F, n: usize }
@noinline
fn text(i: usize) -> String needs Alloc { "{i} of a longer text" }
fn list(i: usize) -> Vec<String> needs Alloc { [text(i), text(i + 1)] }
fn item(i: usize) -> Item needs Alloc { Item { name: text(i), all: list(i), n: i } }
@noinline
fn look(s: str) -> usize { var h = 7usize; for b in s.bytes() { if b > 127 { panic("reads what was given back") }; h = (h * 31 + b as usize) % 1000003 }; h }
fn looks(l: Vec<String>) -> usize { var h = 5usize; for s in l { h = (h * 33 + look(s)) % 1000003 }; h }
fn look_item(i: Item) -> usize { look(i.name) + looks(i.all) + i.n }
fn eats(move s: String) -> usize { look(s) }
fn eats_l(move s: Vec<String>) -> usize { looks(s) }
fn eats_i(move s: Item) -> usize { look_item(s) }
fn small(n: usize) -> usize? { if n % 3 == 2 { None } else { Some(n) } }
fn fails_at(n: usize) -> usize fails Stop { if n % 3 == 1 { fail Stop.Early }; n }
fn waits(move t: Task<usize, never>) -> usize needs Io { Io.wait(move t) }
fn once_run(f: once fn(usize) -> usize, n: usize) -> usize { f(n) }
fn once_maybe(f: once fn(usize) -> usize, n: usize) -> usize { if n % 2 == 0 { f(n) } else { n } }
fn often(f: fn(usize) -> usize, n: usize) -> usize { f(n) + f(n + 1) }
fn runs_two(f: once fn(usize) -> usize, g: fn(usize) -> usize, n: usize) -> usize { f(n) + g(n) }
fn passes(n: usize, f: once fn() -> usize, m: usize) -> usize { n + f() + m }
fn noise(n: usize) -> usize needs Alloc { var k = 0usize; for i in 0..n { k += list(i).len + text(i + 77).len }; k }
'''


class Turns:

    def __init__(self, r):
        self.r = r
        self.c = 0

    def n(self, p='v'):
        self.c += 1
        return f'{p}{self.c}'

    def val(self):
        v = self.n()
        k = self.r.choice('SSLI')
        a = self.r.choice(['k', 'i', 'k + i', '3'])
        mk = {'S': f'text({a})', 'L': f'list({a})', 'I': f'item({a})'}[k]
        lk = {'S': f'look({v})', 'L': f'looks({v})', 'I': f'look_item({v})'}[k]
        et = {'S': f'eats(move {v})', 'L': f'eats_l(move {v})', 'I': f'eats_i(move {v})'}[k]
        return f'let {v} = {mk}', lk, et, v, k

    def work(self, vals, io):
        r = self.r
        parts = []
        for v in vals: parts.append(v[2] if r.random() < TAKEN else v[1])
        e = ' + '.join(parts) or '1'
        pre = ''
        if io:
            pre = r.choice(['', '', 'Io.yield() catch { _ => {} }; ', 'let _ = try Io.sleep(millis(1)); ', 'let _ = noise(2); ', 'let _ = try Io.yield(); let _ = noise(1); '])
        return pre, e

    def spawned(self):
        r = self.r
        vals = [self.val() for _ in range(r.choice([1, 1, 2, 3]))]
        pre, e = self.work(vals, True)
        t, x = self.n('t'), self.n('x')
        lets = '\n'.join(v[0] for v in vals)
        want = ' + '.join(v[1] for v in vals)
        w = self.n('w')
        mv = r.choice(['move || ', 'move || ', '|| '])
        head = f'{lets}\nlet {w} = {want}\n'
        f = f'{mv}{{ {pre}{e} }}'
        form = r.choice(['plain', 'plain', 'named', 'holds', 'list', 'list', 'list', 'function', 'cancel', 'sleeps', 'fails', 'fails in', 'gives', 'gives item', 'both', 'race', 'within', 'nested', 'leaves', 'swapped', 'twice', 'struct task', 'maybe'])
        between = r.choice(['', 'let _ = noise(2)\n', 'Io.yield() catch { _ => {} }\n', 'let _ = noise(1)\nlet _ = try Io.sleep(millis(1))\n'])
        if form == 'plain':
            return f'{head}let {t} = Io.spawn({f})\n{between}got += Io.wait(move {t})\nwant += {w}'
        if form == 'named':
            g = self.n('f')
            return f'{head}let {g} = {f}\nlet {t} = Io.spawn({g})\n{between}got += Io.wait(move {t})\nwant += {w}'
        if form == 'holds':
            g = self.n('f')
            return f'{head}let {g} = Holds {{ f: {f}, n: 3 }}\nlet {t} = Io.spawn({g}.f)\n{between}got += Io.wait(move {t})\nwant += {w}'
        if form == 'list':
            g = self.n('f')
            made, given = r.choice([('', f), (f'let {g} = {f}\n', g), (f'let {g} = {f}\nlet g{g} = move {g}\n', f'g{g}'), (f'let {g} = Holds {{ f: {f}, n: 3 }}\n', f'{g}.f'), (f'let {g} = [{f}]\n', f'{g}[0]'), (f'let ({g}, _) = ({f}, 3)\n', g), (f'let {g} = Some({f}) else {{ continue }}\n', g)])
            return f'var {t}: Vec<Task<usize, _>> = []\nfor i in 0..3usize {{\n{head}{made}{t}.push(Io.spawn({given}))\nwant += {w}\n}}\n{between}for u in move {t} {{ got += Io.wait(move u) }}'
        if form == 'function':
            return f'{head}let {t} = Io.spawn({f})\n{between}got += waits(move {t})\nwant += {w}'
        if form == 'cancel':
            return f'{head}let {t} = Io.spawn(move || {{ Io.sleep(seconds(60))?; {e} }})\n{between}Io.cancel({t})\ngot += Io.wait(move {t}) catch {{ _ => 4 }}\nwant += 4'
        if form == 'sleeps':
            return f'{head}let {t} = Io.spawn(move || {{ Io.sleep(millis(1))?; {e} }})\n{between}got += Io.wait(move {t}) catch {{ _ => 4 }}\nwant += {w}'
        if form == 'fails':
            return f'{head}let {t} = Io.spawn(move || {{ if {vals[0][1]} > 0 {{ fail Stop.Early }}; {e} }})\n{between}got += Io.wait(move {t}) catch {{ _ => 4 }}\nwant += 4'
        if form == 'fails in':
            return f'{head}let {t} = Io.spawn(move || {{ let m = fails_at(k + i)?; {e} + m }})\n{between}got += Io.wait(move {t}) catch {{ _ => 4 }}\nwant += if (k + i) % 3 == 1 {{ 4 }} else {{ {w} + k + i }}'
        if form == 'gives':
            return f'let {x} = text(k)\nlet {w} = look({x})\nlet {t} = Io.spawn(move || {{ {pre}{x} }})\n{between}let b{x} = Io.wait(move {t})\n{r.choice(["", "let _ = noise(1)" + chr(10)])}got += {r.choice(["look(b" + x + ")", "eats(move b" + x + ")"])}\nwant += {w}'
        if form == 'gives item':
            return f'let {x} = text(k)\nlet y{x} = list(i)\nlet {w} = look({x}) + looks(y{x}) + 5\nlet {t} = Io.spawn(move || {{ {pre}Item {{ name: move {x}, all: move y{x}, n: 5 }} }})\n{between}let b{x} = Io.wait(move {t})\ngot += {r.choice(["look_item(b" + x + ")", "eats_i(move b" + x + ")", "look(b" + x + ".name) + looks(b" + x + ".all) + 5"])}\nwant += {w}'
        if form in ('both', 'race'):
            q = self.val()
            p2, e2 = self.work([q], True)
            if form == 'both':
                return f'{head}{q[0]}\nlet q{w} = {q[1]}\nlet (a{t}, b{t}) = Io.both({f}, {r.choice(["move || ", "|| "])}{{ {p2}{e2} }})\ngot += a{t} + b{t}\nwant += {w} + q{w}'
            return f'{head}{q[0]}\nlet q{w} = {q[1]}\nlet a{t} = Io.race({f}, move || {{ {p2}{e2} }})\nif a{t} != {w} && a{t} != q{w} {{ want += 1 }}'
        if form == 'within':
            return f'{head}let r{t} = Io.within(seconds(50), {f}) catch {{ _ => None }}\ngot += if r{t} is Some(y) {{ y }} else {{ 4 }}\nwant += {w}'
        if form == 'nested':
            q = self.val()
            u = self.n('t')
            return f'{head}{q[0]}\nlet q{w} = {q[1]}\nlet {t} = Io.spawn(move || {{ let {u} = Io.spawn(move || {{ {pre}{e} }})\nlet z = {q[1]}\n{between}Io.wait(move {u}) + z }})\n{between}got += Io.wait(move {t})\nwant += {w} + q{w}'
        if form == 'leaves':
            return f'{head}let {t} = Io.spawn({f})\nlet m{t} = small(k + i) else {{ let _ = Io.wait(move {t}); {r.choice(["continue", "break", "return (got, want)"])} }}\ngot += Io.wait(move {t}) + m{t}\nwant += {w} + k + i'
        if form == 'swapped':
            q = self.val()
            return f'{head}{q[0]}\nlet q{w} = {q[1]}\nlet {t} = Io.spawn({f})\nlet u{t} = Io.spawn(move || {{ {q[2] if TAKEN else q[1]} }})\ngot += Io.wait(move u{t})\n{between}got += Io.wait(move {t})\nwant += {w} + q{w}'
        if form == 'twice':
            return f'{head}for j in 0..2usize {{\nlet {t} = Io.spawn(|| {{ {pre}{" + ".join(v[1] for v in vals)} }})\n{between}got += Io.wait(move {t})\nwant += {w}\n}}'
        if form == 'struct task':
            return f'{head}let {t} = Holds {{ f: Io.spawn({f}), n: 3 }}\n{between}got += Io.wait(move {t}.f)\nwant += {w}'
        return f'{head}if k % 2 == 0 {{\nlet {t} = Io.spawn({f})\ngot += Io.wait(move {t})\n}} else {{ got += {w} }}\nwant += {w}'

    def argument(self):
        r = self.r
        vals = [self.val() for _ in range(r.choice([1, 1, 2]))]
        w = self.n('w')
        mv = r.choice(['move |x| ', 'move |x| ', '|x| '])
        head = '\n'.join(v[0] for v in vals) + f'\nlet {w} = {" + ".join(v[1] for v in vals)}\n'
        _, e = self.work(vals, False)
        looks = ' + '.join(v[1] for v in vals)
        d = r.choice(['continue', 'break', 'return (got, want)'])
        a = self.n('a')
        lv = r.choice([f'(small(k + i) else {{ {d} }})', f'(fails_at(k + i) catch {{ _ => {d} }})', 'k'])
        form = r.choice(['once', 'maybe', 'often', 'two', 'passes', 'spawned', 'inner', 'named', 'list', 'both sides', 'task beside'])
        if form == 'once':
            return f'{head}got += once_run({mv}{e} + x, {lv})\nwant += {w} + k' + (' + i' if lv != 'k' else '')
        if form == 'maybe':
            return f'{head}let {a} = once_maybe({mv}{e} + x, {lv})\ngot += {a}\nwant += if {a} > 90 {{ {w} + {"k" if lv == "k" else "k + i"} }} else {{ {"k" if lv == "k" else "k + i"} }}'
        q = 'k' if lv == 'k' else 'k + i'
        if form == 'often':
            return f'{head}got += often({mv}{looks} + x, {lv})\nwant += 2 * {w} + 2 * ({q}) + 1'
        if form == 'two':
            z = self.val()
            return f'{head}{z[0]}\nlet q{w} = {z[1]}\ngot += runs_two({mv}{e} + x, {r.choice(["move |x| ", "|x| "])}{z[1]} + x, {lv})\nwant += {w} + q{w} + 2 * ({q})'
        if form == 'passes':
            return f'{head}got += passes(k, {mv.replace("|x|", "||")}{e}, {lv})\nwant += k + {w} + {q}'
        if form == 'spawned':
            return f'{head}let t{a} = Io.spawn({mv.replace("|x|", "||")}{e})\ngot += once_run(|x| x + Io.wait(move t{a}), k)\nwant += {w} + k'
        if form == 'inner':
            return f'{head}let o{a} = move || {{ once_run(move |x| {e} + x, k) }}\ngot += o{a}()\nwant += {w} + k'
        if form == 'named':
            return f'{head}let f{a} = {mv}{e} + x\ngot += once_run(f{a}, {lv})\nwant += {w} + {q}'
        if form == 'list':
            return f'{head}let l{a}: Vec<usize> = [once_run({mv}{e} + x, {lv}), {lv}]\ngot += l{a}[0] + l{a}[1]\nwant += {w} + 2 * ({q})'
        if form == 'both sides':
            return f'{head}if k % 2 == 0 {{ got += once_run(move |x| {e} + x, {lv}) }} else {{ got += once_maybe(move |x| {looks} + x, 2 * {lv}) - ({q}) }}\nwant += {w} + {q}'
        z = self.val()
        return f'{head}{z[0]}\nlet q{w} = {z[1]}\nlet t{a} = Io.spawn(move || {z[2] if TAKEN else z[1]})\nlet u{a} = once_run({mv}{e} + x, small(k + i) else {{ let _ = Io.wait(move t{a}); {d} }})\ngot += u{a} + Io.wait(move t{a})\nwant += {w} + q{w} + k + i'


class Waited:

    def __init__(self, r):
        self.r = r


    def program(self):
        return program(self.r)


def program(r):
    g = Turns(r); blocks = []
    for _ in range(r.choice([1, 1, 2, 2, 3])):
        blocks.append(g.spawned() if r.random() < .65 else g.argument())
    io = r.choice(['TaskIo.new()', 'TaskIo {}', 'Cores.new(3)', 'Cores.new(2)'])
    body = '\n'.join(('{\n' + b + '\n}') if r.random() < .4 else b for b in blocks)
    return HEAD + f'''fn ways(k: usize) -> (usize, usize) needs Alloc, Io {{
var got = 0usize
var want = 0usize
for i in 0..3usize {{
{body}
}}
(got, want)
}}
fn main() needs Out {{
provide Alloc = Counting.new(ledger())
provide Io = {io}
for k in 0..6usize {{
let (got, want) = ways(k)
if got != want {{ panic("not what it should be: {{got}} and {{want}}") }}
Out.println("{{got}}")
}}
}}
'''


if __name__ == "__main__":
    shared_out.main(Waited)
