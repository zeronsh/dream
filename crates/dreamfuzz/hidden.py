import itertools, re
import givers

givers.HEAD = '''use std.alloc.Arena
use std.refs.{Ref, Slots}
struct Node { n: usize, next: Ref<Node>? = None }
'''
CELLS = {
    'cells': ('Ref<Ref<usize>>', '{a}.set({b}.get())', 'Ref.new(Ref.new(5usize))'),
    'node': ('Ref<Node>', '{a}.next = Some({b})', 'Ref.new(Node { n: 5 })'),
}
MADE = {
    'copied': ('struct S { a: C, b: C }', 'S { a: c1, b: c2 }'),
    'owned': ('struct S { a: C, b: C, v: Vec<usize> }', 'S { a: c1, b: c2, v: [] }'),
}
HOLDERS = {
    'any': ('var x: any T = {s}', '', 'x'),
    'box': ('var x: Box<any T> = Box.new({s})', '', 'x'),
    'box of a box': ('var x: Box<Box<any T>> = Box.new(Box.new({s}))', '', 'x'),
    'list': ('var x: Vec<Box<any T>> = [Box.new({s})]', '', 'x[0]'),
    'field': ('var q = Q {{ w: Box.new({s}), n: 1 }}', 'struct Q { w: Box<any T>, n: usize }', 'q.w'),
    'within': ('var q = Q {{ w: {s}, n: 1 }}', 'struct Q { w: any T, n: usize }', 'q.w'),
    'within a box': ('var q: Box<Q> = Box.new(Q {{ w: {s}, n: 1 }})', 'struct Q { w: any T, n: usize }', 'q.w'),
    'within a list': ('var l: Vec<Q> = [Q {{ w: {s}, n: 1 }}]', 'struct Q { w: any T, n: usize }', 'l[0].w'),
    'within slots': ('var l: Slots<Q> = Slots.new()\n    let k = l.insert(Q {{ w: {s}, n: 1 }})', 'struct Q { w: any T, n: usize }', 'l[k].w'),
    'known': ('var x: Box<S> = Box.new({s})', '', 'x'),
}
USES = {
    'names': 'let a = X.M(0)\n    let b = X.M(1)\n    {ab}',
    'result': 'return X.M(1)',
    'from the new': '{xn}',
    'into the old': '{ox}',
    'named': 'let y = mut X\n    {oy}',
    'handed on': '{ov}',
    'numbers': '{calm}',
}
AGES = ('short', 'same', 'calm')


def cases():
    every = itertools.product(CELLS, itertools.product(HOLDERS, MADE), USES, ('give', 'read'), AGES)
    return [c for c in every if (c[2] == 'numbers') == (c[4] == 'calm') and not (c[2] == 'handed on' and c[3] == 'give')]


def write(k, case):
    cell, (holder, made), use, method, age = case
    C, put, new = CELLS[cell]
    decl, value = MADE[made]
    let, more, x = HOLDERS[holder]
    into = lambda a, b: put.format(a=a, b=b)
    calm = 'c1.get().set(X.M(1).get().get())' if cell == 'cells' else 'c1.n = X.M(1).n'
    body = USES[use].format(ab=into('a', 'b'), xn=into('X.M(0)', 'c2'), ox=into('c1', 'X.M(1)'), oy=into('c1', 'y.M(1)'), ov=into('c1', 'seen(X)'), calm=calm)
    body = let.format(s=value) + '\n    ' + body.replace('X', x).replace('.M(', f'.{method}(')
    gives = ' -> C' + (' from (c1, Alloc)' if age == 'same' else '') if use == 'result' else ''
    first = '{\n    provide Alloc = Arena {}' if age != 'same' else 'needs Alloc {'
    s = f'''{decl}
{more}
trait T {{ fn give(mut self, i: usize) -> C from self
    fn read(self, i: usize) -> C from self }}
impl T for S {{ fn give(mut self, i: usize) -> C from self {{ if i == 0 {{ self.a }} else {{ self.b }} }}
    fn read(self, i: usize) -> C from self {{ if i == 0 {{ self.a }} else {{ self.b }} }} }}
fn seen(x: any T) -> C from x {{ x.read(1) }}
fn kept(c1: C){gives} {first}
    let c2 = {new}
    {body}
}}'''
    s = re.sub(r'\bC\b', C, s)
    return re.sub(r'\b(S|T|Q|seen|kept)\b', lambda m: f'{m[0]}{k}', s) + '\n'


givers.cases, givers.write = cases, write
if __name__ == '__main__':
    givers.main()
