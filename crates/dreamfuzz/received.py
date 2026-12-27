import os
import random
import re
import shutil
import sys

import shared_out

HEAD = '''use counting.{Counting, CountingHere, ledger}
use std.alloc.SharedHeap
use std.cores.Cores
use std.lock.Lock
use std.sync.Atomic
use std.task.{Cancelled, Task, TaskIo}
use std.thread.threads
use std.time.millis
enum Stop { Early }
struct Item { name: String, all: Vec<String>, n: usize }
struct Desk { open: Channel<TYPE>, shut: Lock<Vec<TYPE>> }
@noinline
fn text(i: usize) -> String needs Alloc { "{i} of a longer text" }
fn list(i: usize) -> Vec<String> needs Alloc { [text(i), text(i + 1)] }
fn item(i: usize) -> Item needs Alloc { Item { name: text(i), all: list(i), n: i } }
fn maybe(i: usize) -> Option<String> needs Alloc { if i % 3 == 0 { None } else { Some(text(i)) } }
fn pair(i: usize) -> (String, Vec<String>) needs Alloc { (text(i), list(i)) }
@noinline
fn look(s: str) -> usize { var h = 7usize; for b in s.bytes() { if b > 127 { panic("reads what was given back") }; h = (h * 31 + b as usize) % 1000003 }; h }
fn look_list(l: Vec<String>) -> usize { var h = 5usize; for s in l { h = (h * 33 + look(s)) % 1000003 }; h }
fn look_item(i: Item) -> usize { look(i.name) + look_list(i.all) + i.n }
fn look_maybe(o: Option<String>) -> usize { if o is Some(s) { look(s) } else { 3 } }
fn look_pair(p: (String, Vec<String>)) -> usize { look(p.0) + look_list(p.1) }
fn eats(move v: TYPE) -> usize { LOOK(v) }
fn passes(move v: TYPE) -> TYPE { move v }
fn noise(n: usize) -> usize needs Alloc { var k = 0usize; for i in 0..n { k += list(i).len + text(i + 77).len }; k }
fn next(c: Channel<TYPE>) -> usize? needs Io { let o = c.receive() else { None }; if o is Some(v) { Some(LOOK(v)) } else { None } }
fn next_eaten(c: Channel<TYPE>) -> usize? needs Io { let v = (c.receive() else { None })?; Some(eats(move v)) }
fn popped(l: Lock<Vec<TYPE>>) -> usize? { let v = l.change(|mut p| p.pop())?; Some(LOOK(v)) }
fn drains(c: Channel<TYPE>, sum: Atomic<usize>) needs Io fails Cancelled { while c.receive()? is Some(v) { _ = sum.add(LOOK(v)) } }
fn drains_desk(d: Desk, sum: Atomic<usize>) needs Io { while (d.open.receive() else { None }) is Some(v) { _ = sum.add(LOOK(v)) } }
'''
TYPES = [('String', 'text', 'look'), ('Vec<String>', 'list', 'look_list'), ('Item', 'item', 'look_item'), ('Option<String>', 'maybe', 'look_maybe'), ('(String, Vec<String>)', 'pair', 'look_pair')]


class Received:

    def __init__(self, r):
        self.r = r
        self.count = 0

    def name(self, p):
        self.count += 1
        return f'{p}{self.count}'

    def pause(self):
        return self.r.choice(['', '', '', 'Io.yield()?\n', '_ = noise(1)\n', 'Io.sleep(millis(0))?\n'])

    def uses(self, v):
        r, look = self.r, self.look
        w, n = self.name('w'), self.name('n')
        return r.choice([
            f'_ = sum.add({look}({v}))',
            f'_ = sum.add({look}({v}))\n{self.pause()}',
            f'{self.pause()}_ = sum.add({look}({v}))',
            f'let {w} = move {v}\n{self.pause()}_ = sum.add({look}({w}))',
            f'_ = sum.add(eats(move {v}))',
            f'let {w} = passes(move {v})\n_ = sum.add({look}({w}))',
            f'let {n} = {look}({v})\nif {n} % 2 == 0 {{ _ = sum.add(eats(move {v})) }} else {{ _ = sum.add({n}) }}',
            f'let {n} = {look}({v})\nif {n} % 2 == 0 {{ _ = sum.add({n})\ncontinue }}\n{self.pause()}_ = sum.add({look}({v}))',
            f'let {w} = [move {v}]\n_ = sum.add({look}({w}[0]))',
            f'let {w} = move || {look}({v})\n_ = sum.add({w}())',
            f'let {w} = Some(move {v})\nif {w} is Some(x) {{ _ = sum.add({look}(x)) }}',
            f'let {n} = noise(2)\nif {n} == 0 {{ return }}\n_ = sum.add({look}({v}))',
            f'other.change(|mut p| p.push(move {v}))\nlet {w} = other.change(|mut p| p.pop())\nif {w} is Some(x) {{ _ = sum.add({look}(x)) }}',
        ])

    def drain(self, c):
        return 'Io.yield()?\n' + self.drained(c)

    def drained(self, c):
        r, look = self.r, self.look
        v, last = self.name('v'), self.name('last')
        u = self.uses(v)
        return r.choice([
            f'while {c}.receive()? is Some({v}) {{\n{u}\n}}',
            f'while {c}.receive()? is Some({v}) {{\n{u}\n}}',
            f'loop {{\nlet {v} = {c}.receive()? else {{ break }}\n{u}\n}}',
            f'loop {{\nlet {v} = ({c}.receive() catch {{ _ => return }}) else {{ return }}\n{u}\n}}',
            f'loop {{\nmatch {c}.receive()? {{\nSome({v}) => {{ _ = sum.add({look}({v})) }}\nNone => break\n}}\n}}',
            f'loop {{\nlet o{v} = {c}.receive()?\nif move o{v} is Some({v}) {{\n{u}\n}} else {{ break }}\n}}',
            f'while next({c}) is Some({v}) {{ _ = sum.add({v}) }}',
            f'while next_eaten({c}) is Some({v}) {{ _ = sum.add({v}) }}',
            f'drains({c}, sum)?',
            f'var {last}: Option<{self.type}> = None\nwhile {c}.receive()? is Some({v}) {{\n_ = sum.add({look}({v}))\n{last} = Some(move {v})\n}}\n_ = {last} is Some(_)',
            f'var {last}: Vec<{self.type}> = []\nwhile {c}.receive()? is Some({v}) {{\n{last}.push(move {v})\n}}\nfor x in {last} {{ _ = sum.add({look}(x)) }}',
            f'let {last} = || {{ let o = {c}.receive() else {{ None }}\nif o is Some(x) {{ Some({look}(x)) }} else {{ None }} }}\nwhile {last}() is Some({v}) {{ _ = sum.add({v}) }}',
            f'let {last} = Io.spawn(|| {{ Io.yield()?\nwhile {c}.receive()? is Some({v}) {{\n{u}\n}} }})\nIo.wait(move {last})?',
            f'Io.scope |mut inner| {{\nfor _ in 0..2usize {{ inner.spawn || {{ Io.yield()?\nwhile {c}.receive()? is Some({v}) {{\n{u}\n}} }} }}\n}}?',
        ])

    def side(self, c, may_fail):
        r = self.r
        value = r.choice([f'{self.make}(k + {r.randint(1, 9)})', f'{self.make}(k + {r.randint(1, 9)})', f'({c}.receive() else {{ None }}) else {{ {self.make}(k) }}', f'passes({self.make}(k))'])
        before = r.choice(['', '', 'Io.yield()?\n', 'Io.sleep(millis(1))?\n']) if may_fail else r.choice(['', '', 'Io.yield() else {}\n', 'Io.sleep(millis(1)) else {}\n'])
        fails = f'if noise(3) == 0 {{ fail Cancelled {{}} }}\n' if may_fail else ''
        x = self.name('x')
        return '|| {\n' + r.choice([before + fails + value, fails + before + value, f'let {x} = {value}\n{before}{fails}{x}']) + '\n}'

    def many(self, c):
        r, look, v = self.r, self.look, self.name('v')
        x = self.name('x')
        stop = f'if noise(5) == 0 {{ fail Cancelled {{}} }}\n'
        if r.random() < .5:
            waits = r.choice(['', 'Io.yield()?\n', 'if noise(3) == 0 { Io.sleep(millis(1))? }\n'])
            value = r.choice([f'{self.make}(k + i)', f'{self.make}(k + i)', f'({c}.receive() else {{ None }}) else {{ {self.make}(i) }}'])
            whole = f'Io.map([1usize, 2, 3, 4], {r.randint(1, 5)}, |i| {{ {waits}{stop}{value} }})'
            use = f'for {x} in {v} {{ _ = {look}({x}) }}'
        else:
            late = r.choice(['', 'Io.yield()?\n', 'Io.sleep(millis(1))?\n'])
            own = r.choice(['', stop, f'Io.yield()?\n{stop}'])
            whole = f'Io.scope(|mut some| {{ some.spawn(|| {{ {late}{stop} }})\nlet {x} = {self.make}(k + 2)\n{own}{x} }})'
            use = f'_ = {look}({v})'
        return r.choice([
            f'let {v} = {whole}?\n{use}',
            f'let {v} = {whole} else {{ return }}\n{use}',
            f'if (try {whole}) is Ok({v}) {{ {use} }}',
            f'_ = try {whole}',
        ])

    def raced(self, c):
        r, look, v = self.r, self.look, self.name('v')
        may_fail = r.random() < .6
        a, b = self.side(c, may_fail), self.side(c, r.random() < .5 and may_fail)
        whole = r.choice([f'Io.race({a}, {b})', f'Io.race({a}, {b})', f'Io.both({a}, {b})', f'Io.both({a}, {b})', f'Io.race_each([1usize, 2, 3], |i| {{ if i == noise(4) {{ Io.sleep(millis(1))? }}\nif noise(5) == 0 {{ fail Cancelled {{}} }}\n{self.make}(k + i) }})'])
        fails = 'race_each' in whole or '?' in whole or 'fail ' in whole
        is_pair = whole.startswith('Io.both')
        use = f'_ = {look}({v}.0) + {look}({v}.1)' if is_pair else f'_ = {look}({v})'
        parts = f'let (a{v}, b{v}) = WHOLE\n_ = {look}(a{v}) + {look}(b{v})' if is_pair else f'let {v} = WHOLE\n_ = eats(move {v})'
        if not fails:
            return r.choice([f'let {v} = {whole}\n{use}', parts.replace('WHOLE', whole)])
        return r.choice([
            f'let {v} = {whole}?\n{use}',
            parts.replace('WHOLE', whole + '?'),
            parts.replace('WHOLE', whole + ' else { return }'),
            f'if (try {whole}) is Ok({v}) {{ {use} }}',
            f'let o{v} = try {whole}\n{self.pause()}if o{v} is Ok({v}) {{ {use} }}',
            f'_ = try {whole}',
        ])

    def some(self, c):
        r, look = self.r, self.look
        v, t = self.name('v'), self.name('t')
        if r.random() < .6:
            return self.raced(c) if r.random() < .5 else self.many(c)
        return r.choice([
            f'if {c}.receive()? is Some({v}) {{ _ = other_sum.add({look}({v})) }}',
            f'for _ in 0..2usize {{ let {v} = {c}.receive()? else {{ return }}\nif {look}({v}) % 3 == 0 {{ return }}\n_ = other_sum.add({look}({v})) }}',
            f'let {v} = Io.within(millis(1), || {c}.receive() else {{ None }})?\nif {v} is Some(Some(x)) {{ _ = other_sum.add({look}(x)) }}',
            f'let {v} = Io.race(|| {c}.receive() else {{ None }}, || {{ Io.sleep(millis(1)) else {{}}\nNone }})\nif {v} is Some(x) {{ _ = other_sum.add({look}(x)) }}',
            f'let {v} = Io.race(|| {c}.receive() else {{ None }}, || {c}.receive() else {{ None }})\nif {v} is Some(x) {{ _ = other_sum.add({look}(x)) }}',
            f'let (a{v}, b{v}) = Io.both(|| next({c}), || next_eaten({c}))\n_ = other_sum.add((a{v} else {{ 0 }}) + (b{v} else {{ 0 }}))',
            f'let {t} = Io.spawn(|| {{ while {c}.receive()? is Some({v}) {{ _ = other_sum.add({look}({v}))\nIo.sleep(millis(1))? }} }})\n_ = try Io.yield()\nIo.cancel({t})\nIo.wait(move {t}) catch {{ _ => {{}} }}',
            f'let {t} = Io.spawn(|| {{ {c}.receive()? }})\nlet {v} = Io.wait(move {t})?\nif {v} is Some(x) {{ _ = other_sum.add({look}(x)) }}',
            f'if {c}.receive_now() is Some({v}) {{ _ = other_sum.add({look}({v})) }}',
        ])

    def program(self):
        r = self.r
        self.type, self.make, self.look = r.choice(TYPES)
        make = self.make
        size, count, room = r.choice([1, 2, 3]), r.randint(3, 9), r.choice([1, 2, 4])
        form = r.choice(['scope', 'scope', 'scope', 'spawned', 'early', 'early', 'locks', 'fails', 'desk', 'thread', 'chain'])
        send = f'for i in 0..{count}usize {{ let v = {make}(i + k)\nwant.add(MADE) else {{}}\n{r.choice(["", "", "Io.yield()?" + chr(10)])}c.send(move v) else {{}} }}'.replace('want.add(MADE) else {}', f'_ = want.add({self.look}(v))')
        ends = f'Io.yield()?\n{send}\nc.close()'
        if form == 'scope':
            tasks = [f'tasks.spawn || {{\n{ends}\n}}'] + [f'tasks.spawn {r.choice(["", "", "move "])}|| {{\n{self.drain("c")}\n}}'.replace('spawn move ||', 'spawn ||') for _ in range(size)]
            r.shuffle(tasks)
            if r.random() < .3:
                tasks = [f'let f = || {{\n{self.drain("c")}\n}}', 'tasks.spawn(f)', tasks[0] if 'c.close()' in tasks[0] else f'tasks.spawn || {{\n{ends}\n}}']
            body = 'Io.scope |mut tasks| {\n' + '\n'.join(tasks) + '\n}?'
        elif form == 'spawned':
            body = f'let t = Io.spawn(|| {{\n{self.drain("c")}\n}})\nlet u = Io.spawn(|| {{\n{ends}\n}})\nIo.wait(move u) catch {{ _ => {{}} }}\nIo.wait(move t)?'
        elif form == 'early':
            some = '\n'.join(f'tasks.spawn || {{\n{self.some("c")}\n}}' for _ in range(size))
            body = f'Io.scope |mut tasks| {{\ntasks.spawn || {{\n{ends}\n}}\n{some}\ntasks.spawn || {{ while (c.receive() else {{ None }}) is Some(v) {{ _ = other_sum.add({self.look}(v)) }} }}\n}}?\nwant.store(sum.load())'
        elif form == 'locks':
            get = r.choice([f'while l.change(|mut p| p.pop()) is Some(v) {{ {self.uses("v")} }}', 'while popped(l) is Some(n) { _ = sum.add(n) }', f'loop {{ let v = l.change(|mut p| p.pop()) else {{ break }}\n{self.uses("v")} }}', f'l.change(|mut p| {{ while p.pop() is Some(v) {{ _ = sum.add({self.look}(v)) }} }})'])
            body = f'for i in 0..{count}usize {{ let v = {make}(i + k)\n_ = want.add({self.look}(v))\nl.change(|mut p| p.push(move v)) }}\nIo.scope |mut tasks| {{\nfor _ in 0..{size}usize {{ tasks.spawn || {{\n{get}\nIo.yield()?\n}} }}\n}}?'
        elif form == 'fails':
            body = f'Io.scope |mut tasks| {{\ntasks.spawn || {{\n{ends}\n}}\ntasks.spawn || {{ while c.receive()? is Some(v) {{ _ = other_sum.add({self.look}(v))\nif {self.look}(v) % 2 == 0 {{ fail Cancelled.Now }} }} }}\ntasks.spawn || {{\n{self.some("c")}\n}}\ntasks.spawn || {{ while (c.receive() else {{ None }}) is Some(v) {{ _ = other_sum.add({self.look}(v)) }} }}\n}} catch {{ _ => {{}} }}\nwant.store(sum.load())'
        elif form == 'desk':
            body = f'let d = Desk {{ open: Channel.new({room}), shut: Lock.new([]) }}\nIo.scope |mut tasks| {{\ntasks.spawn || {{\n{ends.replace("c.", "d.open.")}\n}}\ntasks.spawn || {{ {r.choice(["drains_desk(d, sum)", "while d.open.receive()? is Some(v) { " + self.uses("v") + " }"])} }}\n}}?'
        elif form == 'thread':
            get = r.choice(['while popped(l) is Some(n) { _ = sum.add(n) }', f'while l.change(|mut p| p.pop()) is Some(v) {{ _ = sum.add({self.look}(v)) }}', f'loop {{ let v = l.change(|mut p| p.pop()) else {{ break }}\n_ = sum.add(eats(move v)) }}'])
            body = f'for i in 0..{count}usize {{ let v = {make}(i + k)\n_ = want.add({self.look}(v))\nl.change(|mut p| p.push(move v)) }}\nthreads(|mut t| {{\nfor _ in 0..{size}usize {{ t.start(|| {{ {get} }}) }}\n}})'
        else:
            v = self.name('v')
            body = f'let e = Channel<{self.type}>.new({room})\nIo.scope |mut tasks| {{\ntasks.spawn || {{\n{ends}\n}}\ntasks.spawn || {{ while c.receive()? is Some({v}) {{ {self.pause()}e.send(move {v}) else {{}} }}\ne.close() }}\ntasks.spawn || {{\n{self.drain("e")}\n}}\n}}?'
        body = body.replace('fail Cancelled.Now', 'return')
        io = r.choice(['TaskIo.new()', 'TaskIo {}', 'Cores.new(3)', 'Cores.new(2)'])
        heap = r.choice(['Counting', 'CountingHere', 'CountingHere']) if 'TaskIo' in io else 'Counting'
        head = HEAD.replace('TYPE', self.type).replace('LOOK', self.look)
        return head + f'''fn ways(k: usize, sum: Atomic<usize>, other_sum: Atomic<usize>, want: Atomic<usize>) needs Alloc, Io fails Cancelled {{
let c = Channel<{self.type}>.new({room})
let l = Lock<Vec<{self.type}>>.new([])
let other = Lock<Vec<{self.type}>>.new([])
{body}
}}
fn main() needs Out {{
let book = ledger()
let sums = Arena.new(4096)
provide Alloc = sums
provide Io = {io}
for k in 0..4usize {{
let (sum, other_sum, want) = (Atomic(0usize), Atomic(0usize), Atomic(0usize))
{{
provide Alloc = {heap}.new(book)
ways(k, sum, other_sum, want) else {{}}
}}
let (got, all) = (sum.load(), want.load())
if got != all {{ panic("not what it should be: {{got}} and {{all}}") }}
let left = book.count()
if left > 0 {{ panic("stays: {{left}}") }}
Out.println("{{got}}")
}}
}}
'''


def judged(made, dream, seed, home, more):
    said = shared_out.judged_as_ever(made, dream, seed, home, more)
    folder = home / str(seed)
    if said[0].startswith('WRONG') or said[0] == 'stops by itself':
        path = folder / 'main.dream'
        if not path.exists():
            folder.mkdir(exist_ok=True)
            shutil.copy(shared_out.HERE / 'counting.dream', folder / 'counting.dream')
            path.write_text(made(random.Random(seed)).program())
        for way in shared_out.MODES:
            for code, out, err in shared_out.ran(dream, [*way, *more], path, 3):
                found = re.search(rb'panic: (stays: \d+|given back twice|used by another thread|not what it should be|reads what was given back)', err)
                if found and not found[1].startswith(b'stays'):
                    return f'WRONG: {found[1].decode()}', seed, way
                if found:
                    told = shared_out.finished([dream, 'check', '--leaks', 'main.dream'], folder)
                    return ('told that it stays' if b'W0526' in told[1] + told[2] else 'WRONG: stays without a word'), seed, f'{way} {found[1].decode()}'
        return f'WRONG: {said[0]}', seed, said[2]
    return said


def finished(command, folder, seconds=60):
    return shared_out.finished_as_ever(command, folder, seconds if seconds > 30 else 10)


shared_out.judged_as_ever, shared_out.judged = shared_out.judged, judged
shared_out.finished_as_ever, shared_out.finished = shared_out.finished, finished

if __name__ == '__main__':
    shared_out.main(Received)
