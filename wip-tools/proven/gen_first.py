out=open('/tmp/p/head.dream').read()+'''
ghost fn one_added(x: u64, d: bool, y: u64, z: u64, c: bool, i: usize)
    requires x + HALF * HALF * (d as u64) == y + z + c as u64
    ensures x * power(i) + d as u64 * (HALF * HALF * power(i)) == y * power(i) + z * power(i) + c as u64 * power(i)
{}

ghost fn one_taken(x: u64, d: bool, y: u64, z: u64, c: bool, i: usize)
    requires x + z + c as u64 == y + HALF * HALF * (d as u64)
    ensures x * power(i) + z * power(i) + c as u64 * power(i) == y * power(i) + d as u64 * (HALF * HALF * power(i))
{}

ghost fn flag_moves(d: bool, i: usize)
    requires i < 9223372036854775807
    ensures d as u64 * power(i + 1) == d as u64 * (HALF * HALF * power(i))
{
    assert power(i + 1) == HALF * HALF * power(i) by next(i)
}

ghost fn limb_moves(x: u64, i: usize)
    requires i < 9223372036854775807
    ensures x * power(i + 1) == x * (HALF * HALF * power(i))
{
    assert power(i + 1) == HALF * HALF * power(i) by next(i)
}

ghost fn times_step(x: u64, up: u64, d: bool, high: u64, c: bool, y: u64, f: u64, i: usize)
    requires x + HALF * HALF * (up + d as u64) == y * f + high + c as u64
    ensures x * power(i) + (up + d as u64) * (HALF * HALF * power(i)) == y * f * power(i) + (high + c as u64) * power(i)
{}

ghost fn fits(y: u64, f: u64, high: u64, c: bool, x: u64, up: u64, d: bool)
    requires high + c as u64 <= u64.MAX && x + HALF * HALF * (up + d as u64) == y * f + high + c as u64
    ensures up + d as u64 <= f
{
    assert y * f <= (HALF * HALF - 1) * f
}

ghost fn times_sum(r: [u64], a: [u64], i: usize, x: u64, f: u64, out: u64, into: u64, start: u64)
    requires i < r.len && i < a.len && r[i] == x
    requires value(r[..i]) + into * power(i) == value(a[..i]) * f + start
    requires x * power(i) + out * (HALF * HALF * power(i)) == a[i] * f * power(i) + into * power(i)
    ensures value(r[..i + 1]) + out * power(i + 1) == value(a[..i + 1]) * f + start
{
    assert value(r[..i + 1]) == value(r[..i]) + r[i] * power(i) by longer(r, i)
    assert value(r[..i + 1]) == value(r[..i]) + x * power(i)
    assert value(a[..i + 1]) == value(a[..i]) + a[i] * power(i) by longer(a, i)
    assert value(a[..i + 1]) * f == value(a[..i]) * f + a[i] * power(i) * f
    assert out * power(i + 1) == out * (HALF * HALF * power(i)) by limb_moves(out, i)
}

@inline
fn step(y: u64, f: u64, high: u64, c: bool) -> (u64, u64, bool)
    requires high + c as u64 <= u64.MAX
    ensures result.0 + HALF * HALF * (result.1 + result.2 as u64) == y * f + high + c as u64
    ensures result.1 + result.2 as u64 <= f
{
    let (low, up) = mul_wide(y, f)
    let (x, d) = add_carry(low, high, c)
    assert up + d as u64 <= f by fits(y, f, high, c, x, up, d)
    (x, up, d)
}
'''
KINDS=[('add','add_carry','+'),('sub','sub_borrow','-')]
def widths(call,ws,final):
    o=''
    first=ws[0]
    o+=f'''    while i + {first} <= n
        INV
    {{
        {call(first)}
        i += {first}
    }}
'''
    for w in ws[1:]:
        o+=f'''    if i + {w} <= n {{
        {call(w)}
        i += {w}
    }}
'''
    o+='    match n - i {\n'
    for w in range(1,8):
        body=call(w).replace('\n        ','\n            ')
        o+=f'''        {w} => {{
            {body}
            assert {final}
        }}
'''
    o+=f'''        _ => assert {final}
    }}
'''
    return o
for name,op,sign in KINDS:
    inv={'add':'value(r[..{i}]) + {c} as u64 * power({i}) == value(a[..{i}]) + value(b[..{i}]) + start as u64','sub':'value(r[..{i}]) + value(b[..{i}]) + start as u64 == value(a[..{i}]) + {c} as u64 * power({i})'}[name]
    I=lambda i,c: inv.format(i=i,c=c)
    lem={'add':'assert x * power(i) + d as u64 * (HALF * HALF * power(i)) == a[i] * power(i) + b[i] * power(i) + c as u64 * power(i) by one_added(x, d, a[i], b[i], c, i)','sub':'assert x * power(i) + b[i] * power(i) + c as u64 * power(i) == a[i] * power(i) + d as u64 * (HALF * HALF * power(i)) by one_taken(x, d, a[i], b[i], c, i)'}[name]
    out+=f'''
@inline
fn {name}_one(mut r: [u64], a: [u64], b: [u64], i: usize, c: bool, start: bool) -> bool
    requires a.len == r.len && b.len == r.len && i < r.len
    requires {I('i','c')}
    ensures {I('i + 1','result')}
{{
    let (x, d) = {op}(a[i], b[i], c)
    {lem}
    r[i] = x
    assert r[i] == x
    assert value(r[..i + 1]) == value(r[..i]) + r[i] * power(i) by longer(r, i)
    assert value(r[..i + 1]) == value(r[..i]) + x * power(i)
    assert value(a[..i + 1]) == value(a[..i]) + a[i] * power(i) by longer(a, i)
    assert value(b[..i + 1]) == value(b[..i]) + b[i] * power(i) by longer(b, i)
    assert d as u64 * power(i + 1) == d as u64 * (HALF * HALF * power(i)) by flag_moves(d, i)
    d
}}

@inline
fn {name}_block<const N: usize>(mut r: [u64], a: [u64], b: [u64], at: usize, c: bool, start: bool) -> bool
    requires a.len == r.len && b.len == r.len && at + N <= r.len
    requires {I('at','c')}
    ensures {I('at + N','result')}
{{
    var d = c
    for k in 0..N
        invariant {I('at + k','d')}
    {{
        d = {name}_one(mut r, a, b, at + k, d, start)
    }}
    d
}}

@noinline
@checked
pub fn {name}(mut r: [u64], a: [u64], b: [u64], start: bool = false) -> bool
    requires a.len == r.len && b.len == r.len
    ensures {'value(r) + result as u64 * power(r.len) == value(a) + value(b) + start as u64' if name=='add' else 'value(r) + value(b) + start as u64 == value(a) + result as u64 * power(r.len)'}
{{
    let n = r.len
    var c = start
    var i = 0
'''+widths(lambda w:f'c = {name}_block<{w}>(mut r, a, b, i, c, start)' ,[16,8],'value(r) + c as u64 * power(r.len) == value(a) + value(b) + start as u64' if name=='add' else 'value(r) + value(b) + start as u64 == value(a) + c as u64 * power(r.len)').replace('INV','invariant i <= n && '+I('i','c'))+'''    c
}
'''
out+='''
@inline
fn times_one(mut r: [u64], a: [u64], i: usize, f: u64, high: u64, c: bool, start: u64) -> (u64, bool)
    requires a.len == r.len && i < r.len && high + c as u64 <= u64.MAX
    requires value(r[..i]) + (high + c as u64) * power(i) == value(a[..i]) * f + start
    ensures result.0 + result.1 as u64 <= u64.MAX
    ensures value(r[..i + 1]) + (result.0 + result.1 as u64) * power(i + 1) == value(a[..i + 1]) * f + start
{
    let (x, up, d) = step(a[i], f, high, c)
    assert x * power(i) + (up + d as u64) * (HALF * HALF * power(i)) == a[i] * f * power(i) + (high + c as u64) * power(i) by times_step(x, up, d, high, c, a[i], f, i)
    r[i] = x
    assert r[i] == x
    assert value(r[..i + 1]) + (up + d as u64) * power(i + 1) == value(a[..i + 1]) * f + start by times_sum(r, a, i, x, f, up + d as u64, high + c as u64, start)
    (up, d)
}

@inline
fn times_block<const N: usize>(mut r: [u64], a: [u64], at: usize, f: u64, high: u64, start: u64) -> u64
    requires a.len == r.len && at + N <= r.len
    requires value(r[..at]) + high * power(at) == value(a[..at]) * f + start
    ensures value(r[..at + N]) + result * power(at + N) == value(a[..at + N]) * f + start
{
    var (up, c) = (high, false)
    for k in 0..N
        invariant up + c as u64 <= u64.MAX
        invariant value(r[..at + k]) + (up + c as u64) * power(at + k) == value(a[..at + k]) * f + start
    {
        let (x, d) = times_one(mut r, a, at + k, f, up, c, start)
        up = x
        c = d
    }
    up + c as u64
}

@noinline
@checked
pub fn times(mut r: [u64], a: [u64], f: u64, start: u64 = 0) -> u64
    requires a.len == r.len
    ensures value(r) + result * power(r.len) == value(a) * f + start
{
    let n = r.len
    var high = start
    var i = 0
'''+widths(lambda w:f'high = times_block<{w}>(mut r, a, i, f, high, start)',[8],'value(r) + high * power(r.len) == value(a) * f + start').replace('INV','invariant i <= n && value(r[..i]) + high * power(i) == value(a[..i]) * f + start')+'''    high
}
'''

for name,op in [('add_to','add_carry'),('sub_from','sub_borrow')]:
    add=name=='add_to'
    on='carry_on' if add else 'borrow_on'
    def rel(new,c,upto,old,extra):
        return f'{new} + {c} as u64 * {upto} == {old} + {extra}' if add else f'{new} + {extra} == {old} + {c} as u64 * {upto}'
    lem='assert x * power(i) + d as u64 * (HALF * HALF * power(i)) == before * power(i) + a[i] * power(i) + c as u64 * power(i) by one_added(x, d, before, a[i], c, i)' if add else 'assert x * power(i) + a[i] * power(i) + c as u64 * power(i) == before * power(i) + d as u64 * (HALF * HALF * power(i)) by one_taken(x, d, before, a[i], c, i)'
    lem0=lem.replace('a[i]','0').replace('+ 0 * power(i) ','').replace(', c, i)',', true, i)').replace('c as u64 * power(i)','power(i)')
    blockrel='value(r) + result as u64 * power(at + N) + value(a[..at]) == value(old(r)) + value(a[..at + N]) + c as u64 * power(at)' if add else 'value(r) + value(a[..at + N]) + c as u64 * power(at) == value(old(r)) + value(a[..at]) + result as u64 * power(at + N)'
    out+=f'''
@inline
fn {name}_one(mut r: [u64], a: [u64], i: usize, c: bool) -> bool
    requires i < r.len && i < a.len
    ensures {rel('value(r)','result','power(i + 1)','value(old(r))','a[i] * power(i) + c as u64 * power(i)')}
{{
    let before = r[i]
    let (x, d) = {op}(before, a[i], c)
    {lem}
    r[i] = x
    assert r[i] == x
    assert value(r) + old(r)[i] * power(i) == value(old(r)) + r[i] * power(i) by changed(old(r), r, i)
    assert value(r) + before * power(i) == value(old(r)) + x * power(i)
    assert d as u64 * power(i + 1) == d as u64 * (HALF * HALF * power(i)) by flag_moves(d, i)
    d
}}

@inline
fn {name}_block<const N: usize>(mut r: [u64], a: [u64], at: usize, c: bool) -> bool
    requires at + N <= r.len && at + N <= a.len
    ensures {blockrel}
{{
    var d = c
    for k in 0..N
        invariant {blockrel.replace('at + N','at + k').replace('result','d')}
    {{
        assert value(a[..at + k + 1]) == value(a[..at + k]) + a[at + k] * power(at + k) by longer(a, at + k)
        d = {name}_one(mut r, a, at + k, d)
    }}
    d
}}

@inline
fn {on}_one(mut r: [u64], i: usize) -> bool
    requires i < r.len
    ensures {rel('value(r)','result','power(i + 1)','value(old(r))','power(i)')}
{{
    let before = r[i]
    let (x, d) = {op}(before, 0, true)
    {lem0}
    r[i] = x
    assert r[i] == x
    assert value(r) + old(r)[i] * power(i) == value(old(r)) + r[i] * power(i) by changed(old(r), r, i)
    assert value(r) + before * power(i) == value(old(r)) + x * power(i)
    assert d as u64 * power(i + 1) == d as u64 * (HALF * HALF * power(i)) by flag_moves(d, i)
    d
}}

@checked
pub fn {on}(mut r: [u64], from: usize, start: bool) -> bool
    requires from <= r.len
    ensures {rel('value(r)','result','power(r.len)','value(old(r))','start as u64 * power(from)')}
{{
    var c = start
    var i = from
    while c && i < r.len
        invariant i <= r.len && {rel('value(r)','c','power(i)','value(old(r))','start as u64 * power(from)')}
    {{
        c = {on}_one(mut r, i)
        i += 1
    }}
    c
}}

@noinline
@checked
pub fn {name}(mut r: [u64], a: [u64], start: bool = false) -> bool
    requires a.len <= r.len
    ensures {rel('value(r)','result','power(r.len)','value(old(r))','value(a) + start as u64')}
{{
    let n = a.len
    var c = start
    var i = 0
'''+widths(lambda w:f'c = {name}_block<{w}>(mut r, a, i, c)',[16,8],'r.len >= n && '+rel('value(r)','c','power(n)','value(old(r))','value(a) + start as u64')).replace('INV','invariant i <= n && '+rel('value(r)','c','power(i)','value(old(r))','value(a[..i]) + start as u64'))+f'''    assert {rel('value(r)','c','power(n)','value(old(r))','value(a) + start as u64')}
    ghost let b = r
    let d = {on}(mut r, n, c)
    assert {rel('value(r)','d','power(r.len)','value(b)','c as u64 * power(n)')}
    d
}}
'''

out+='''
ghost fn moved(a: [u64], b: [u64], i: usize)
    requires a == b
    ensures value(a) * power(i) == value(b) * power(i)
{
    assert value(a) == value(b)
}

ghost fn cut(a: [u64], i: usize, j: usize)
    requires i <= j && j <= a.len
    ensures value(a[..j]) == value(a[..i]) + value(a[i..j]) * power(i)
{
    assert a[..j][..i] == a[..i] && a[..j][i..] == a[i..j]
    assert value(a[..j]) == value(a[..j][..i]) + value(a[..j][i..]) * power(i) by joined(a[..j], i)
    assert value(a[..j][i..]) * power(i) == value(a[i..j]) * power(i) by moved(a[..j][i..], a[i..j], i)
}

ghost fn same_segment(a: [u64], b: [u64], i: usize, j: usize)
    requires i <= j && j <= a.len && j <= b.len && a[i..j] == b[i..j]
    ensures value(a[..j]) + value(b[..i]) == value(b[..j]) + value(a[..i])
{
    assert a[..j][..i] == a[..i]
    assert b[..j][..i] == b[..i]
    assert a[..j][i..] == a[i..j]
    assert b[..j][i..] == b[i..j]
    assert value(a[..j]) == value(a[..j][..i]) + value(a[..j][i..]) * power(i) by joined(a[..j], i)
    assert value(b[..j]) == value(b[..j][..i]) + value(b[..j][i..]) * power(i) by joined(b[..j], i)
    assert value(a[..j][i..]) == value(b[..j][i..])
    assert value(a[..j][i..]) * power(i) == value(b[..j][i..]) * power(i)
}

ghost fn scale_step(r: [u64], first: [u64], f: u64, i: usize)
    requires i < r.len && r.len == first.len && r[i..] == first[i..]
    ensures value(first[..i + 1]) * f == value(first[..i]) * f + r[i] * f * power(i)
{
    assert r[i] == r[i..][0] && first[i] == first[i..][0]
    assert value(first[..i + 1]) == value(first[..i]) + first[i] * power(i) by longer(first, i)
    assert first[i] * f * power(i) == r[i] * f * power(i)
}

ghost fn sums_scaled(a: [u64], b: [u64], c: [u64], d: [u64], f: u64)
    requires value(a) + value(b) == value(c) + value(d)
    ensures value(a) * f + value(b) * f == value(c) * f + value(d) * f
{}

ghost fn scale_sum(b: [u64], first: [u64], i: usize, j: usize, f: u64)
    requires i <= j && j <= b.len && b.len == first.len && b[i..] == first[i..]
    ensures value(b[..j]) * f + value(first[..i]) * f == value(first[..j]) * f + value(b[..i]) * f
{
    assert b[i..j] == b[i..][..j - i] && first[i..j] == first[i..][..j - i]
    assert value(b[..j]) + value(first[..i]) == value(first[..j]) + value(b[..i]) by same_segment(b, first, i, j)
    assert value(b[..j]) * f + value(first[..i]) * f == value(first[..j]) * f + value(b[..i]) * f by sums_scaled(b[..j], first[..i], first[..j], b[..i], f)
}

@inline
fn scale_one(mut r: [u64], i: usize, f: u64, high: u64, c: bool) -> (u64, bool)
    requires i < r.len && high + c as u64 <= u64.MAX
    ensures result.0 + result.1 as u64 <= u64.MAX
    ensures r[..i] == old(r)[..i] && r[i + 1..] == old(r)[i + 1..]
    ensures value(r[..i + 1]) + (result.0 + result.1 as u64) * power(i + 1) == value(r[..i]) + old(r)[i] * f * power(i) + (high + c as u64) * power(i)
{
    let before = r[i]
    let (x, up, d) = step(before, f, high, c)
    assert x * power(i) + (up + d as u64) * (HALF * HALF * power(i)) == before * f * power(i) + (high + c as u64) * power(i) by times_step(x, up, d, high, c, before, f, i)
    r[i] = x
    assert r[i] == x
    assert value(r[..i + 1]) == value(r[..i]) + r[i] * power(i) by longer(r, i)
    assert value(r[..i + 1]) == value(r[..i]) + x * power(i)
    assert (up + d as u64) * power(i + 1) == (up + d as u64) * (HALF * HALF * power(i)) by limb_moves(up + d as u64, i)
    (up, d)
}

@inline
fn scale_block<const N: usize>(mut r: [u64], at: usize, f: u64, high: u64) -> u64
    requires at + N <= r.len
    ensures r[at + N..] == old(r)[at + N..]
    ensures value(r[..at + N]) + result * power(at + N) + value(old(r)[..at]) * f == value(old(r)[..at]) + value(old(r)[..at + N]) * f + high * power(at)
{
    var (up, c) = (high, false)
    for k in 0..N
        invariant up + c as u64 <= u64.MAX && r[at + k..] == old(r)[at + k..]
        invariant value(r[..at + k]) + (up + c as u64) * power(at + k) + value(old(r)[..at]) * f == value(old(r)[..at]) + value(old(r)[..at + k]) * f + high * power(at)
    {
        assert value(old(r)[..at + k + 1]) * f == value(old(r)[..at + k]) * f + r[at + k] * f * power(at + k) by scale_step(r, old(r), f, at + k)
        assert r[at + k + 1..] == r[at + k..][1..] && old(r)[at + k + 1..] == old(r)[at + k..][1..]
        let (x, d) = scale_one(mut r, at + k, f, up, c)
        up = x
        c = d
    }
    up + c as u64
}

@noinline
pub fn scale(mut r: [u64], f: u64, start: u64 = 0) -> u64
    ensures value(r) + result * power(r.len) == value(old(r)) * f + start
{
    let n = r.len
    var high = start
    var i = 0
'''+widths(lambda w:f'''ghost let b = r
        high = scale_block<{w}>(mut r, i, f, high)
        assert value(b[..i + {w}]) * f + value(old(r)[..i]) * f == value(old(r)[..i + {w}]) * f + value(b[..i]) * f by scale_sum(b, old(r), i, i + {w}, f)
        assert r[i + {w}..] == b[i + {w}..] && b[i + {w}..] == b[i..][{w}..] && old(r)[i + {w}..] == old(r)[i..][{w}..]''',[8],'value(r) + high * power(r.len) == value(old(r)) * f + start').replace('INV','invariant i <= n && r[i..] == old(r)[i..] && value(r[..i]) + high * power(i) == value(old(r)[..i]) * f + start')+'''    high
}
'''

out+='''
ghost fn below(a: [u64], f: u64)
    ensures value(a) * f + f <= power(a.len) * f
{
    assert value(a) + 1 <= power(a.len) by bounded(a)
}

ghost fn highest(n: usize, f: u64)
    ensures power(n) * f + (HALF * HALF - 1) <= power(n) * (HALF * HALF - 1) + f
{}

ghost fn never_over(r: [u64], b: [u64], a: [u64], f: u64, high: u64, up: u64, c: bool)
    requires r.len == a.len && b.len == a.len
    requires value(r) + (up + c as u64) * power(a.len) == value(b) + value(a) * f + high
    ensures up + c as u64 <= u64.MAX
{
    assert value(b) + 1 <= power(b.len) by bounded(b)
    assert value(a) * f + f <= power(a.len) * f by below(a, f)
    assert power(a.len) * f + (HALF * HALF - 1) <= power(a.len) * (HALF * HALF - 1) + f by highest(a.len, f)
    assert value(b) + 1 <= power(a.len)
    assert value(a) * f + (HALF * HALF - 1) <= power(a.len) * (HALF * HALF - 1)
    assert high <= HALF * HALF - 1
    assert value(a) * f + high <= power(a.len) * (HALF * HALF - 1)
    assert value(r) >= 0
    assert value(b) + value(a) * f + high + 1 <= power(a.len) + power(a.len) * (HALF * HALF - 1)
    assert (up + c as u64) * power(a.len) <= value(b) + value(a) * f + high
    assert (up + c as u64) * power(a.len) + 1 <= power(a.len) + power(a.len) * (HALF * HALF - 1)
    assert (up + c as u64) * power(a.len) < HALF * HALF * power(a.len)
}

ghost fn out_moves(out: u64, i: usize, k: usize, j: usize)
    requires i + k == j && j <= 9223372036854775807
    ensures out * power(j) == out * power(k) * power(i)
{
    assert power(i + k) == power(i) * power(k) by powers(i, k)
}
'''
for name,sign in [('add_times','add'),('sub_times','sub')]:
    add=sign=='add'
    seg=(lambda new,old,out_,p,more: f'{new} + {out_} * {p} == {old} + {more}') if add else (lambda new,old,out_,p,more: f'{new} + {more} == {old} + {out_} * {p}')
    inner='add_to_block' if add else 'sub_from_block'
    ens=seg('value(r)','value(b)','out','power(k)','value(a) * f + high')
    enp=seg('value(r) * power(i)','value(b) * power(i)','out','power(k) * power(i)','value(a) * f * power(i) + high * power(i)')
    out+=f'''
ghost fn {name}_scaled(r: [u64], b: [u64], a: [u64], k: usize, i: usize, f: u64, high: u64, out: u64)
    requires {ens}
    ensures {enp}
{{}}

ghost fn {name}_sum(r: [u64], b: [u64], a: [u64], i: usize, j: usize, f: u64, high: u64, out: u64)
    requires i <= j && j <= a.len && j <= 9223372036854775807 && r.len == a.len && b.len == a.len && r[..i] == b[..i]
    requires {seg('value(r[i..j])','value(b[i..j])','out','power(j - i)','value(a[i..j]) * f + high')}
    ensures {seg('value(r[..j])','value(b[..j])','out','power(j)','value(a[..j]) * f + high * power(i)').replace(' == ',' + value(a[..i]) * f == ') if add else 'value(r[..j]) + value(a[..j]) * f + high * power(i) == value(b[..j]) + value(a[..i]) * f + out * power(j)'}
{{
    assert value(r[..j]) == value(r[..i]) + value(r[i..j]) * power(i) by cut(r, i, j)
    assert value(b[..j]) == value(b[..i]) + value(b[i..j]) * power(i) by cut(b, i, j)
    assert value(a[..j]) == value(a[..i]) + value(a[i..j]) * power(i) by cut(a, i, j)
    assert value(a[..j]) * f == value(a[..i]) * f + value(a[i..j]) * power(i) * f
    assert out * power(j) == out * power(j - i) * power(i) by out_moves(out, i, j - i, j)
    assert {seg('value(r[i..j]) * power(i)','value(b[i..j]) * power(i)','out','power(j - i) * power(i)','value(a[i..j]) * f * power(i) + high * power(i)')} by {name}_scaled(r[i..j], b[i..j], a[i..j], j - i, i, f, high, out)
}}

@inline
fn {inner}s<const N: usize>(mut r: [u64], a: [u64]) -> bool
    requires r.len == N && a.len == N
    ensures {seg('value(r)','value(old(r))','result as u64','power(N)','value(a)')}
{{
    assert a[..0 + N] == a && value(a[..0]) == 0
    assert value(a[..0 + N]) == value(a)
    assert 0 + N == N && power(0 + N) == power(N)
    {inner}<N>(mut r, a, 0, false)
}}

@inline
fn {name}_block<const N: usize>(mut r: [u64], a: [u64], at: usize, f: u64, high: u64) -> u64
    requires a.len == r.len && at + N <= r.len
    ensures r[..at] == old(r)[..at] && r[at + N..] == old(r)[at + N..]
    ensures {seg('value(r[..at + N])','value(old(r)[..at + N])','result','power(at + N)','value(a[..at + N]) * f + high * power(at)').replace(' == ',' + value(a[..at]) * f == ') if add else 'value(r[..at + N]) + value(a[..at + N]) * f + high * power(at) == value(old(r)[..at + N]) + value(a[..at]) * f + result * power(at + N)'}
{{
    var x = [0u64; N]
    let up = times_block<N>(mut x, a[at..at + N], 0, f, high, high)
    assert value(x) + up * power(N) == value(a[at..at + N]) * f + high
    let c = {inner}s<N>(mut r[at..at + N], x)
    assert r[..at] == old(r)[..at]
    assert r[at + N..] == old(r)[at + N..]
    assert {seg('value(r[at..at + N])','value(old(r)[at..at + N])','c as u64','power(N)','value(x)')}
    assert {seg('value(r[at..at + N])','value(old(r)[at..at + N])','(up + c as u64)','power(N)','value(a[at..at + N]) * f + high')}
    assert up + c as u64 <= u64.MAX by never_over({'r[at..at + N], old(r)[at..at + N]' if add else 'old(r)[at..at + N], r[at..at + N]'}, a[at..at + N], f, high, up, c)
    let out = up + c as u64
    assert {seg('value(r[..at + N])','value(old(r)[..at + N])','out','power(at + N)','value(a[..at + N]) * f + high * power(at)').replace(' == ',' + value(a[..at]) * f == ') if add else 'value(r[..at + N]) + value(a[..at + N]) * f + high * power(at) == value(old(r)[..at + N]) + value(a[..at]) * f + out * power(at + N)'} by {name}_sum(r, old(r), a, at, at + N, f, high, out)
    out
}}

@noinline
@checked
pub fn {name}(mut r: [u64], a: [u64], f: u64, start: u64 = 0) -> u64
    requires a.len == r.len
    ensures {seg('value(r)','value(old(r))','result','power(r.len)','value(a) * f + start')}
{{
    let n = r.len
    var high = start
    var i = 0
'''+widths(lambda w:f'''ghost let b = r
        high = {name}_block<{w}>(mut r, a, i, f, high)
        assert b[i..i + {w}] == b[i..][..{w}] && old(r)[i..i + {w}] == old(r)[i..][..{w}]
        assert value(b[..i + {w}]) + value(old(r)[..i]) == value(old(r)[..i + {w}]) + value(b[..i]) by same_segment(b, old(r), i, i + {w})
        assert r[i + {w}..] == b[i + {w}..] && b[i + {w}..] == b[i..][{w}..] && old(r)[i + {w}..] == old(r)[i..][{w}..]''',[8],seg('value(r)','value(old(r))','high','power(r.len)','value(a) * f + start')).replace('INV','invariant i <= n && r[i..] == old(r)[i..] && '+seg('value(r[..i])','value(old(r)[..i])','high','power(i)','value(a[..i]) * f + start'))+'''    high
}
'''
out+='''
ghost fn times_same(a: [u64], b: [u64], x: u64)
    requires value(b) == x
    ensures value(a) * value(b) == value(a) * x
{}

ghost fn powers_same(x: u64, i: usize, k: usize)
    requires i == k
    ensures x * power(i) == x * power(k)
{}

ghost fn row_scaled(r: [u64], s: [u64], a: [u64], f: u64, out: u64, j: usize)
    requires value(r) + out * power(a.len) == value(s) + value(a) * f
    ensures value(r) * power(j) + out * power(a.len) * power(j) == value(s) * power(j) + value(a) * (f * power(j))
{}

ghost fn rows_joined(a: [u64], b: [u64], j: usize)
    requires j < b.len
    ensures value(a) * value(b[..j + 1]) == value(a) * value(b[..j]) + value(a) * (b[j] * power(j))
{
    assert value(b[..j + 1]) == value(b[..j]) + b[j] * power(j) by longer(b, j)
}

ghost fn row(r: [u64], s: [u64], a: [u64], b: [u64], j: usize, out: u64)
    requires j < b.len && a.len + j < r.len && r.len == s.len && r[..j] == s[..j] && r[a.len + j] == out
    requires value(r[j..a.len + j]) + out * power(a.len) == value(s[j..a.len + j]) + value(a) * b[j]
    requires value(s[..a.len + j]) == value(a) * value(b[..j])
    ensures value(r[..a.len + j + 1]) == value(a) * value(b[..j + 1])
{
    let n = a.len
    assert value(r[..n + j + 1]) == value(r[..n + j]) + r[n + j] * power(n + j) by longer(r, n + j)
    assert value(r[..n + j]) == value(r[..j]) + value(r[j..n + j]) * power(j) by cut(r, j, n + j)
    assert value(s[..n + j]) == value(s[..j]) + value(s[j..n + j]) * power(j) by cut(s, j, n + j)
    assert out * power(n + j) == out * power(n) * power(j) by out_moves(out, j, n, n + j)
    assert value(r[j..n + j]) * power(j) + out * power(n) * power(j) == value(s[j..n + j]) * power(j) + value(a) * (b[j] * power(j)) by row_scaled(r[j..n + j], s[j..n + j], a, b[j], out, j)
    assert value(a) * value(b[..j + 1]) == value(a) * value(b[..j]) + value(a) * (b[j] * power(j)) by rows_joined(a, b, j)
}

@checked
fn multiply_short(mut r: [u64], a: [u64], b: [u64])
    requires r.len == a.len + b.len && b.len > 0
    ensures value(r) == value(a) * value(b)
{
    let n = a.len
    let first = times(mut r[..n], a, b[0])
    r[n] = first
    assert value(r[..n]) + first * power(n) == value(a) * b[0]
    assert value(r[..n + 1]) == value(r[..n]) + r[n] * power(n) by longer(r, n)
    assert value(b[..1]) == value(b[..0]) + b[0] * power(0) by longer(b, 0)
    assert value(b[..0]) == 0 && power(0) == 1
    assert value(b[..1]) == b[0]
    assert value(a) * value(b[..1]) == value(a) * b[0] by times_same(a, b[..1], b[0])
    for j in 1..b.len
        invariant value(r[..n + j]) == value(a) * value(b[..j])
    {
        ghost let s = r
        let out = add_times(mut r[j..n + j], a, b[j], 0)
        assert r[j..n + j].len == n
        assert power(r[j..n + j].len) == power(n)
        assert value(r[j..n + j]) + out * power(r[j..n + j].len) == value(s[j..n + j]) + value(a) * b[j]
        assert out * power(r[j..n + j].len) == out * power(n) by powers_same(out, r[j..n + j].len, n)
        assert value(r[j..n + j]) + out * power(n) == value(s[j..n + j]) + value(a) * b[j]
        assert r[..j] == s[..j]
        ghost let t = r
        r[n + j] = out
        assert r[j..n + j] == t[j..n + j] && r[..j] == t[..j]
        assert value(r[j..n + j]) == value(t[j..n + j])
        assert value(r[j..n + j]) + out * power(n) == value(s[j..n + j]) + value(a) * b[j]
        assert value(r[..n + j + 1]) == value(a) * value(b[..j + 1]) by row(r, s, a, b, j, out)
    }
}
'''
open('/tmp/p/x.dream','w').write('use std.intrinsics.{add_carry, mul_wide, sub_borrow}\n\n'+out)
