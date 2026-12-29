import collections
import concurrent.futures
import os
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile
import time
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-loops-"))
FUNCTIONS = int(os.environ.get("LOOPS_IN_A_PROGRAM") or 24)
FLAGS = set(pathlib.Path("/proc/cpuinfo").read_text().split()) if os.path.exists("/proc/cpuinfo") else set()
WIDE = ["znver5", "znver4", "cascadelake", "sapphirerapids", "skylake"] if "avx512_vnni" in FLAGS and "avx512_bf16" in FLAGS else []
NATIVE = ["x86-64-v3", "alderlake", "znver3"] if "avx2" in FLAGS else []
if "avx_vnni" not in FLAGS and "alderlake" in NATIVE:
    NATIVE.remove("alderlake")
ARM = ["armv8-a", "cortex-a72", "cortex-a76", "neoverse-n1", "neoverse-v1", "neoverse-v2", "apple-m1"]
WASM = ["wasm", "wasm-relaxed"]
QEMU = shutil.which("qemu-aarch64")
NODE = shutil.which("node")

INTS = ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64"]
FLOATS = ["f32", "f64"]
SIZE = {"u8": 1, "i8": 1, "bool": 1, "u16": 2, "i16": 2, "u32": 4, "i32": 4, "f32": 4, "u64": 8, "i64": 8, "f64": 8, "usize": 8}
BITS = {t: 8 * s for t, s in SIZE.items()}

HEAD = """@trusted

use std.intrinsics.{int_to_ptr, mut_slice_from_raw, size_of, slice_ptr}
use std.rt.map_plain
use std.sys

const PAGE: usize = 65536

struct Place {
    at: usize
}

fn place() -> Place {
    let at = map_plain(3 * PAGE)
    sys.forbid(at, PAGE)
    sys.forbid(at + 2 * PAGE, PAGE)
    Place { at: at + PAGE }
}

impl Place {
    fn mine<T>(self, count: usize, bytes: usize, last: bool) -> mut [T] {
        let from = if last { self.at + PAGE - count * bytes } else { self.at }
        let before = mut mut_slice_from_raw(int_to_ptr<u8>(from), count * bytes)
        for i in 0..before.len { before[i] = 0 }
        mut_slice_from_raw(int_to_ptr<T>(from), count)
    }
}

@noinline
fn turn(x: u64) -> u64 {
    let a = x ^ (x << 13)
    let b = a ^ (a >> 7)
    b ^ (b << 17)
}

@noinline
fn mix(h: u64, x: u64) -> u64 { ((h ^ x) *% 0x9e3779b97f4a7c15).rotate_left(23) }

"""


def filler(t):
    lines = ["@noinline", f"fn fill_{t}(mut xs: [{t}], seed: u64, way: u32) {{", "    var s = seed", "    for i in 0..xs.len {", "        s = turn(s)", "        let k = (s >> 33) % 100"]
    if t == "bool":
        lines += ["        xs[i] = if way == 0 { k < 50 } else if way == 1 { k < 3 } else { k < 97 }"]
    elif t in FLOATS:
        big = {"f32": "[f32.MAX, f32.MIN, f32.INFINITY, -f32.INFINITY, f32.NAN, -0.0f32, 0.0f32, 1.0e-40f32, 2147483648.0f32, -2147483904.0f32, 16777216.0f32, 0.1f32]", "f64": "[f64.MAX, f64.MIN, f64.INFINITY, -f64.INFINITY, f64.NAN, -0.0, 0.0, 1.0e-310, 9223372036854775808.0, -9223372036854777856.0, 4503599627370497.5, 0.1]"}[t]
        lines += [f"        let plain = ((s >> 20) % 400) as {t} * 0.25{t} - 40.0{t}", "        xs[i] = if way == 0 {", "            plain", "        } else if way == 1 {", f"            ((s >> 11) as i64 -% (1i64 << 51)) as {t} * 1.0e-9{t}", "        } else if way == 2 {", f"            if k < 30 {{ {big}[(s >> 45) as usize % 12] }} else {{ plain }}", "        } else {", f"            if k < 2 {{ plain }} else {{ 1.5{t} }}", "        }"]
        lines[-2] = f"            if way > 3 {{ {big}[way as usize % 4] }} else if k < 2 {{ plain }} else {{ 1.5{t} }}"
    else:
        lines += ["        xs[i] = if way == 0 {", f"            (s >> 20) as {t} & 15", "        } else if way == 1 {", f"            (s >> 17) as {t}", "        } else if way == 2 {", f"            if k < 20 {{ {t}.MAX }} else if k < 40 {{ {t}.MIN }} else if k < 60 {{ {t}.MAX -% ((s >> 50) as {t} & 3) }} else if k < 70 {{ 0 }} else {{ (s >> 40) as {t} }}", "        } else {", f"            if way == 4 {{ {t}.MIN }} else if way == 5 {{ {t}.MAX }} else if k < 2 {{ (s >> 40) as {t} & 7 }} else {{ 3 }}", "        }"]
    return "\n".join(lines + ["    }", "}", ""])


def bits_of(t, x):
    if t == "bool":
        return f"(if {x} {{ 1u64 }} else {{ 0 }})"
    if t in FLOATS:
        return f"seen_{t}({x})"
    return f"({x} as u64)"


def folder(t):
    lines = []
    if t in FLOATS:
        lines += ["@noinline", f"fn seen_{t}(x: {t}) -> u64 {{ if x != x {{ 77 }} else {{ x.to_bits() as u64 }} }}"]
    lines += ["@noinline", f"fn fold_{t}(xs: [{t}], start: u64) -> u64 {{", "    var h = start", "    for i in 0..xs.len { h = mix(h, " + bits_of(t, "xs[i]") + ") }", "    h", "}", ""]
    return "\n".join(lines)


class Slice:
    def __init__(self, name, ty, changes, stride, low, high):
        self.name, self.ty, self.changes, self.stride, self.low, self.high, self.record = name, ty, changes, stride, low, high, None


class Record:
    def __init__(self, name, fields, ordered):
        self.name, self.fields, self.ordered = name, fields, ordered

    def text(self):
        lines = (["@ordered"] if self.ordered else []) + [f"struct {self.name} {{"] + [f"    x{k}: {t}" for k, t in enumerate(self.fields)] + ["}", ""]
        lines += ["@noinline", f"fn fill_{self.name}(mut xs: [{self.name}], seed: u64, way: u32) {{", "    var s = seed", "    for i in 0..xs.len {"]
        for k, t in enumerate(self.fields):
            lines += ["        s = turn(s)", f"        var v{k}: [{t}; 1] = [{'false' if t == 'bool' else '0.0' if t in FLOATS else '0'}]", f"        fill_{t}(mut v{k}, s | 1, way)", f"        xs[i].x{k} = v{k}[0]"]
        lines += ["    }", "}", "@noinline", f"fn fold_{self.name}(xs: [{self.name}], start: u64) -> u64 {{", "    var h = start", "    for i in 0..xs.len {"]
        lines += [f"        h = mix(h, {bits_of(t, f'xs[i].x{k}')})" for k, t in enumerate(self.fields)]
        return "\n".join(lines + ["    }", "    h", "}", ""])


RECORDS = [
    Record("Pair", ["i32", "i32"], False),
    Record("Point", ["f32", "f32", "f32"], False),
    Record("Body", ["f64", "f64", "f64", "f64"], False),
    Record("Pixel", ["u8", "u8", "u8", "u8"], False),
    Record("Color", ["u8", "u8", "u8"], False),
    Record("Mixed", ["u8", "i32", "i64", "u16"], True),
    Record("Entry", ["u32", "u16", "u16", "u64"], False),
    Record("Sample", ["i16", "i16"], False),
    Record("Item", ["u64", "bool", "f32"], False),
    Record("Wide", ["i64", "i64", "u32", "u32", "f64", "i16", "i8"], False),
    Record("Five", ["f32", "f32", "f32", "f32", "f32"], False),
    Record("Six", ["i32", "i32", "i32", "i32", "u32", "u32"], False),
]


CLASSICS = """
var (i, j) = (0usize, n)
while i < j { j -= 1; let t = b[i]; b[i] = b[j]; b[j] = t; i += 1 }
---
for i in 0..n / 2 { let t = b[i]; b[i] = b[n - 1 - i]; b[n - 1 - i] = t }
---
var (i, k) = (0usize, 0usize)
while i < n { if i == 0 || b[i] != b[k] { if i > 0 { k += 1 }; b[k] = b[i] }; i += 1 }
h = mix(h, k as u64)
---
for i in 1..n { let x = b[i]; var j = i; while j > 0 && b[j - 1] > x { b[j] = b[j - 1]; j -= 1 }; b[j] = x }
---
for i in 0..n { for j in 0..n - 1 - i { if b[j] > b[j + 1] { let t = b[j]; b[j] = b[j + 1]; b[j + 1] = t } } }
---
var i = 0usize
while i < n && a[i] == c[i] { i += 1 }
h = mix(h, i as u64)
---
var i = 0usize
while i < n { if a[i] == k { break }; i += 1 }
h = mix(h, i as u64)
---
var i = n
while i > 0 && a[i - 1] != k { i -= 1 }
h = mix(h, i as u64)
---
for i in 0..n - 1 { b[i] = b[i + 1] }
---
var i = n
while i > 1 { i -= 1; b[i] = b[i - 1] }
---
for i in D..n { b[i] = b[i - D] }
---
for i in D..n { b[i] = b[i - D] +% a[i] }
---
for i in 0..n - D { b[i + D] = b[i] ^ k }
---
for i in 0..n - D { b[i] = b[i + D] +% 1 }
---
for i in (0..n - D).rev() { b[i + D] = b[i] }
---
for i in D..n { b[i] = max(b[i - D], b[i]) }
---
var (i, j, o) = (0usize, 0usize, 0usize)
while i < n / 2 && j < n - n / 2 { if a[i] <= c[j] { b[o] = a[i]; i += 1 } else { b[o] = c[j]; j += 1 }; o += 1 }
h = mix(h, (i * 1000 + j) as u64)
---
var o = 0usize
for i in 0..n { if a[i] < k { b[o] = a[i]; o += 1 } }
for i in 0..n { if !(a[i] < k) { b[o] = a[i]; o += 1 } }
---
var (lo, hi) = (0usize, n)
while lo < hi { let mid = (lo + hi) / 2; if a[mid] < k { lo = mid + 1 } else { hi = mid } }
h = mix(h, lo as u64)
---
var (run, best) = (0usize, 0usize)
for i in 1..n { if a[i] == a[i - 1] { run += 1 } else { run = 0 }; best = max(best, run) }
h = mix(h, best as u64)
---
var (first, second) = (T.MIN, T.MIN)
for x in a { if x > first { second = first; first = x } else if x > second { second = x } }
h = mix(mix(h, first as u64), second as u64)
---
var (low, high) = (T.MAX, T.MIN)
for x in a { low = min(low, x); high = max(high, x) }
h = mix(mix(h, low as u64), high as u64)
---
var s = 0T
for (x, y) in a.iter().zip(c.iter()) { s +%= x *% y }
h = mix(h, s as u64)
---
var s = 0i64
for (x, y) in a.iter().zip(c.iter()) { s +%= x as i64 *% y as i64 }
h = mix(h, s as u64)
---
var s = 0i32
for i in 0..n { s +%= (a[i] as i16 as i32) *% (c[i] as i16 as i32) }
h = mix(h, s as u64)
---
var s = 0u32
for i in 0..n { let d = a[i] as i32 -% c[i] as i32; s +%= (if d < 0 { 0 -% d } else { d }) as u32 }
h = mix(h, s as u64)
---
var s = 0u64
for i in 0..n { s +%= a[i].abs_diff(c[i]) }
h = mix(h, s)
---
for (i, x) in a.iter().enumerate() { b[n - 1 - i] = x }
---
for i in 0..n { b[i] = (((a[i] as u64) +% (c[i] as u64) +% 1) >> 1) as T }
---
for i in 0..n { let t = a[i] as i32 +% c[i] as i32; b[i] = (if t > 255 { 255 } else if t < 0 { 0 } else { t }) as T }
---
for i in 0..n { b[i] = max(min(a[i], 100T), 3T) }
---
var s = 0u64
for x in a { s +%= x.count_ones() as u64 }
h = mix(h, s)
---
var bits = 0u64
for i in 0..min(n, 64) { if a[i] == k { bits |= 1u64 << (i as u32) } }
h = mix(h, bits)
---
var left = [0u32; 16]
for x in a { left[(x as u64 & 15) as usize] += 1 }
for x in left { h = mix(h, x as u64) }
---
var carry = 0u64
for i in 0..n { let t = a[i] as u64 +% c[i] as u64 +% carry; b[i] = t as T; carry = t >> (T.BITS % 64) & 1 }
h = mix(h, carry)
---
for i in 0..n { b[i] = c[(a[i] as u64 % n as u64) as usize] }
---
h = mix(h, a.iter().map(|x| x *% k).filter(|x| x > 5).count() as u64)
h = mix(h, a.iter().map(|x| x as u64 & 1023).sum())
h = mix(h, a.iter().position(|x| x == k) else { 777 } as u64)
---
h = mix(h, (if a.iter().any(|x| x == k) { 1 } else { 0 }))
h = mix(h, (if a.iter().all(|x| x >= k) { 1 } else { 0 }))
h = mix(h, a.iter().max() else { 9 } as u64)
h = mix(h, a.rev().min() else { 9 } as u64)
---
h = mix(h, (if a == c { 1 } else { 0 }))
h = mix(h, (if a.contains(k) { 1 } else { 0 }))
---
for x in a.rev().skip(D) { h = h *% 31 +% x as u64 }
---
for i in 0..n / 4 { b[i * 4] = a[i * 4 + 3]; b[i * 4 + 1] = a[i * 4 + 2]; b[i * 4 + 2] = a[i * 4 + 1]; b[i * 4 + 3] = a[i * 4] }
---
for i in 0..n / 4 { let s = a[i * 4] +% a[i * 4 + 1] +% a[i * 4 + 2] +% a[i * 4 + 3]; b[i] = s }
---
for i in 0..n / 3 { b[i] = a[i * 3] +% 2T *% a[i * 3 + 1] -% a[i * 3 + 2] }
---
for i in 0..n / 2 { b[i] = a[2 * i]; b[n / 2 + i] = a[2 * i + 1] }
---
for i in 0..n / 2 { b[2 * i] = a[i]; b[2 * i + 1] = a[n / 2 + i] }
---
var gap = n / 2
while gap > 0 { for i in gap..n { let x = b[i]; var j = i; while j >= gap && b[j - gap] > x { b[j] = b[j - gap]; j -= gap }; b[j] = x }; gap /= 2 }
---
let w = m + 1
for y in 0..n / w { for x in 0..w { b[y * w + x] = a[y * w + (w - 1 - x)] } }
---
let w = m + 1
let r = n / w
for y in 0..r { for x in 0..w { b[x * r + y] = a[y * w + x] } }
---
let w = m + 3
if n / w > 2 { for y in 1..n / w - 1 { for x in 1..w - 1 { b[y * w + x] = a[(y - 1) * w + x] +% a[y * w + x - 1] +% a[y * w + x] *% k +% a[y * w + x + 1] +% a[(y + 1) * w + x] } } }
---
let w = m + 3
if n / w > 1 { for y in 1..n / w { for x in 1..w { b[y * w + x] = max(b[(y - 1) * w + x], b[y * w + x - 1]) +% a[y * w + x] } } }
---
let w = m + 1
for y in 0..n / w { var s = 0T; for x in 0..w { s +%= a[y * w + x] *% c[x] }; b[y] = s }
---
let w = m + 1
for y in 0..n / w { for x in 0..w { b[x] = b[x] +% a[y * w + x] *% k } }
---
let w = m + 1
for y in 0..n / w { for x in 0..w { b[y * w + x] = if x < y { a[y * w + x] } else { c[y * w + x] } } }
---
var q = 1usize
while q * q <= n { q += 1 }
q -= 1
for i in 0..q { for j in 0..q { var s = 0T; for z in 0..q { s = s +% a[i * q + z] *% c[z * q + j] }; b[i * q + j] = s } }
---
var q = 1usize
while q * q <= n { q += 1 }
q -= 1
for i in 0..q { for z in 0..q { let t = a[i * q + z]; for j in 0..q { b[i * q + j] = b[i * q + j] +% t *% c[z * q + j] } } }
---
var q = 1usize
while q * q <= n { q += 1 }
q -= 1
for i in 0..q { for j in 0..i { let t = b[i * q + j]; b[i * q + j] = b[j * q + i]; b[j * q + i] = t } }
---
for d in 1..min(n, 9) { for i in d..n { b[i] = b[i] +% a[i - d] *% c[d] } }
---
if n > 8 { for i in 0..n - 8 { var s = 0T; for j in 0..8 { s = s +% a[i + j] *% c[j] }; b[i] = s } }
---
var left = n
var at = 0usize
while left >= 8 { for j in 0..8 { b[at + j] = a[at + j] ^ k }; at += 8; left -= 8 }
while left > 0 { b[at] = a[at] ^ k; at += 1; left -= 1 }
---
var c8 = 200u8
var s = 0u64
for x in a { s +%= x as u64 *% c8 as u64; c8 +%= 7 }
h = mix(h, s)
---
var x8 = 0u8
for i in 0..n { x8 = x8 +% 1; if x8 == 0 { h = mix(h, i as u64) }; b[i] = x8 as T }
---
var s = 0u16
for x in a { s +%= x as u8 as u16 }
h = mix(h, s as u64)
---
var s = 0i32
for x in a { s +%= x as i8 as i32 }
h = mix(h, s as u64)
---
var s = 0i64
for x in a { s +%= x as i16 as i64 }
h = mix(h, s as u64)
---
var s = 0u32
for i in 0..n { if a[i] > c[i] { s += 1 } }
h = mix(h, s as u64)
---
var s = 0u8
for i in 0..n { if a[i] != k { s +%= 1 } }
h = mix(h, s as u64)
---
for i in 0..n { if a[i] > k { b[i] = c[i] } else if a[i] == c[i] { b[i] = b[i] +% 1 } else { b[i] = 0 } }
---
for i in 0..n { b[i] = match a[i] as u64 & 7 { 0 => c[i], 1 | 2 => k, 3 => a[i] -% c[i], 4 => a[i] >> 1, _ => 0 } }
---
var state = 0u32
for x in a { state = match state { 0 => if x == k { 1 } else { 0 }, 1 => if x == k { 2 } else { 0 }, _ => if x > k { 0 } else { 2 } }; h = h *% 3 +% state as u64 }
---
var s = 1u32
for x in a { s = (s ^ x as u32) *% 16777619 }
h = mix(h, s as u64)
---
var (s1, s2) = (1u32, 0u32)
for x in a { s1 = (s1 + (x as u32 & 255)) % 65521; s2 = (s2 + s1) % 65521 }
h = mix(h, (s2 << 16 | s1) as u64)
---
var s = 0T
for x in a { s = s +| x }
h = mix(h, s as u64)
for x in a { s = s -| x }
h = mix(h, s as u64)
---
for i in 0..n { b[i] = (a[i] +| c[i]) -| k }
---
for i in 0..n { let x = a[i]; b[i] = x << 3 | x >> (T.BITS - 3) }
---
for i in 0..n { b[i] = (a[i] as i64 * 3 / 7) as T }
""".strip().split("\n---\n")
FLOAT_CLASSICS = """
var s = 0.0T
for x in a { s += x }
h = mix(h, seen_T(s))
---
var s = 0.0T
for i in 0..n { s += a[i] * c[i] }
h = mix(h, seen_T(s))
---
var s = 0.0
for i in 0..n { let d = a[i] as f64 - c[i] as f64; s += d * d }
h = mix(h, seen_f64(s))
---
for i in 0..n { b[i] = b[i] + k * a[i] }
---
for i in 0..n { b[i] = a[i].mul_add(k, c[i]) }
---
var (low, high) = (T.INFINITY, -T.INFINITY)
for x in a { if x < low { low = x }; if x > high { high = x } }
h = mix(mix(h, seen_T(low)), seen_T(high))
---
var (at, best) = (0usize, -T.INFINITY)
for i in 0..n { if a[i] > best { best = a[i]; at = i } }
h = mix(mix(h, seen_T(best)), at as u64)
---
var s = 0u32
for i in 0..n { if a[i] < k { s += 1 } }
h = mix(h, s as u64)
---
var s = 0u32
for i in 0..n { if !(a[i] < k) { s += 1 } }
h = mix(h, s as u64)
---
var s = 0i64
for x in a { s +%= x as i32 as i64 }
h = mix(h, s as u64)
---
var s = 0u64
for x in a { s +%= x as u8 as u64 +% x as u64 }
h = mix(h, s)
---
for i in 0..n { b[i] = (a[i] as i64) as T }
---
for i in 0..n { b[i] = if a[i] > 0.0 { a[i].sqrt() } else { -a[i] } }
---
for i in 0..n { b[i] = if a[i] != a[i] { 0.0 } else if a[i] > 1.0 { 1.0 } else if a[i] < -1.0 { -1.0 } else { a[i] } }
---
for i in 0..n { b[i] = (i as T) * k + c[i] / 3.0 }
---
let w = m + 1
for y in 0..n / w { var s = 0.0T; for x in 0..w { s += a[y * w + x] * c[x] }; b[y] = s }
---
var q = 1usize
while q * q <= n { q += 1 }
q -= 1
for i in 0..q { for z in 0..q { let t = a[i * q + z]; for j in 0..q { b[i * q + j] += t * c[z * q + j] } } }
---
var q = 1usize
while q * q <= n { q += 1 }
q -= 1
for i in 0..q { for j in 0..q { var s = 0.0T; for z in 0..q { s += a[i * q + z] * c[z * q + j] }; b[i * q + j] = s } }
---
if n > 2 { for i in 1..n - 1 { b[i] = 0.25 * a[i - 1] + 0.5 * a[i] + 0.25 * a[i + 1] } }
---
if n > 2 { for i in 1..n - 1 { b[i] = 0.25 * b[i - 1] + 0.5 * b[i] + 0.25 * b[i + 1] } }
---
for i in 0..n / 2 { let (x, y) = (a[2 * i], a[2 * i + 1]); let (u, v) = (c[2 * i], c[2 * i + 1]); b[2 * i] = x * u - y * v; b[2 * i + 1] = x * v + y * u }
---
var (x, y, z) = (0.0T, 0.0T, 0.0T)
for i in 0..n / 3 { x += a[3 * i]; y += a[3 * i + 1]; z += a[3 * i + 2] }
h = mix(mix(mix(h, seen_T(x)), seen_T(y)), seen_T(z))
---
var i = 0usize
while i < n && a[i] <= k { i += 1 }
h = mix(h, i as u64)
---
var s = k
for x in a { s = s * 0.5 + x }
h = mix(h, seen_T(s))
---
for i in 1..n { let x = b[i]; var j = i; while j > 0 && b[j - 1] > x { b[j] = b[j - 1]; j -= 1 }; b[j] = x }
""".strip().split("\n---\n")
LONG_NESTS = ("for i in 1..n { let x", "for i in 0..n { for j", "var gap", "while q * q")


class Classic:
    def __init__(self, r, name):
        self.r, self.name = r, name
        self.floats = r.random() < 0.25
        self.ty = r.choice(FLOATS if self.floats else INTS)
        self.body = r.choice(FLOAT_CLASSICS if self.floats else CLASSICS)
        self.kinds = ["classic"]
        self.shape = self.body.split("\n")[0][:30].replace(",", "")
        self.quick = not any(w in self.body for w in LONG_NESTS)
        self.scalars = [("k", self.ty)]
        self.slices = [Slice(n, self.ty, n == "b", 1, 0, 0) for n in "abc"]

    def text(self):
        r, t = self.r, self.ty
        away = r.choice([1, 1, 2, 3, 4, 5, 7, 8, 12, 16, 31, 32, 33, 64])
        lines = [] if r.random() < 0.1 else ["@noinline"]
        lines.append(f"fn {self.name}(a: [{t}], mut b: [{t}], c: [{t}], n: usize, m: usize, k: {t}) -> u64 {{")
        lines.append(f"    if n < {away + 1} {{ return 3 }}" if "D" in self.body else "    if n == 0 { return 3 }")
        lines.append("    var h = 1u64")
        if r.random() < 0.3:
            lines.append("    let (a, c) = (a[0..n], c[0..n])")
        body = self.body.replace("seen_T", f"seen_{t}")
        out = []
        for k, word in enumerate(body):
            before, after = body[k - 1] if k else " ", body[k + 1] if k + 1 < len(body) else " "
            alone = not (before.isalpha() or before == "_") and not (after.isalnum() or after == "_")
            out.append(t if word == "T" and alone else str(away) if word == "D" and alone and not before.isdigit() else word)
        lines += ["    " + l for l in "".join(out).split("\n")]
        return "\n".join(lines + ["    h", "}", ""])


class Loop:
    def __init__(self, r, name, may_stop):
        self.r, self.name, self.may_stop = r, name, may_stop
        self.slices = []
        self.scalars = []
        self.vars = []
        self.locals = []
        self.head = []
        self.count = 0
        self.kinds = []
        self.quick = True
        self.records = 0.35 if r.random() < 0.25 else 0
        self.simple = r.random() < 0.6
        self.bent = 0.4 if r.random() < 0.3 else 0
        self.tables = []
        self.tabled = 0.15 if r.random() < 0.12 else 0
        self.floats = r.random() < 0.25
        base = r.choice(FLOATS if self.floats else INTS)
        near = [t for t in INTS if SIZE[t] in (SIZE[base], SIZE[base] * 2, SIZE[base] // 2)]
        self.types = [base] * 4 + (near if r.random() < 0.6 else []) + ([r.choice(INTS + FLOATS)] if r.random() < 0.3 else [])

    def fresh(self, name):
        self.count += 1
        return f"{name}{self.count}"

    def pick(self):
        return self.r.choice(self.types)

    def slice(self, changes=False, ty=None, stride=None, fields=False):
        r = self.r
        if fields and r.random() < self.records:
            made = [s for s in self.slices if s.record and (s.changes or not changes) and (ty is None or ty in s.record.fields)]
            if made and (r.random() < 0.7 or len(self.slices) > 6):
                return r.choice(made)
            fit = [x for x in RECORDS if ty is None or ty in x.fields]
            if fit and len(self.slices) < 7:
                s = Slice("abcdefgjklopqrstuvwxyz"[len(self.slices)], "", changes or r.random() < 0.3, r.choice([1, 1, 1, 1, 2]), 0, 0)
                s.record = r.choice(fit)
                self.slices.append(s)
                return s
        old = [s for s in self.slices if not s.record and (s.changes or not changes) and (ty is None or s.ty == ty) and (stride is None or s.stride == stride)]
        if old and (r.random() < 0.6 or len(self.slices) > 6):
            return r.choice(old)
        ty = ty or ("bool" if r.random() < 0.05 else self.pick())
        stride = stride or r.choice([1] * 10 + [2, 2, 3, 4])
        s = Slice("abcdefgjklopqrstuvwxyz"[len(self.slices)], ty, changes or r.random() < 0.15, stride, 0, 0)
        self.slices.append(s)
        return s

    def at(self, s, ty=None):
        if s.record:
            whole = s.record
            s.record = None
            place = self.at(s)
            s.record = whole
            return place + f".x{self.r.choice([k for k, t in enumerate(whole.fields) if t == ty])}"
        r = self.r
        i = "i"
        if r.random() < self.bent:
            k = r.choice([2, 2, 3, 4, 5, 8, 16, 64])
            i = r.choice([f"i / {k}", f"i / {k}", f"(i + {r.randrange(k)}) / {k}", f"i >> {r.choice([1, 2, 3, 6])}", "n - 1 - i", f"i % {k}", f"i & {r.choice([1, 3, 6, 7, 12, 15, 31])}", f"i / {k} * {r.randrange(1, k + 1)}"])
        if s.stride == 1:
            k = r.choice([0] * 8 + [1, 1, 2, 3, 4, 7, 8, 16, 17]) if r.random() < 0.5 else 0
            if k and r.random() < 0.5 and i == "i":
                s.low = max(s.low, k)
                self.low = max(self.low, k)
                return f"{s.name}[i - {k}]"
            s.high = max(s.high, k)
            return f"{s.name}[{i} + {k}]" if k else f"{s.name}[{i}]"
        k = r.randrange(s.stride)
        i = i if i == "i" else f"({i})"
        return f"{s.name}[{i} * {s.stride} + {k}]" if k else f"{s.name}[{s.stride} * {i}]"

    def local(self, t):
        r = self.r
        old = [x for x in self.tables if x[1] == t]
        if old and r.random() < 0.7:
            n, _, size = r.choice(old)
        else:
            n, size = self.fresh("q"), r.choice([2, 3, 4, 7, 8, 8, 16, 16, 32, 64])
            self.tables.append((n, t, size))
        return f"{n}[{r.choice([f'i % {size}', f'i % {size}', str(r.randrange(size)), f'(i + {r.randrange(9)}) % {size}', f'i / 3 % {size}'])}]"

    def leaf(self, t):
        r = self.r
        k = r.random()
        if r.random() < self.tabled:
            return self.local(t)
        if k < 0.12:
            return self.number(t)
        if k < 0.25:
            same = [n for n, x in self.scalars if x == t]
            if same:
                return r.choice(same)
            n = self.fresh("k")
            self.scalars.append((n, t))
            return n
        named = [n for n, x in self.locals if x == t]
        if named and k < 0.5:
            return r.choice(named)
        if k < (0.51 if self.simple else 0.54) and t != "bool":
            return f"(i as {t})"
        return self.at(self.slice(ty=t, fields=True), t)

    def number(self, t):
        r = self.r
        if t == "bool":
            return r.choice(["true", "false"])
        if t in FLOATS:
            return r.choice(["0.0", "1.0", "0.5", "2.0", "3.25", "0.1", "100.0", "1.0e10"]) + t
        top = (1 << (BITS[t] - (t[0] == "i"))) - 1
        return f"{r.choice([0, 1, 1, 2, 3, 5, 7, 10, 15, 16, 31, 63, 64, 100, 127, top, top - 1, top // 2, r.randrange(top)])}{t}"

    def widened(self, u, t, d):
        r = self.r
        k = r.random()
        if d <= 0 or k < 0.1:
            return f"({self.leaf(t)} as {u})" if r.random() < 0.8 else f"{r.choice([1, 2, 3, 7, 8, 16, 77, 100, 127, 128, 255])}{u}"
        a, b = self.widened(u, t, d - 1), self.widened(u, t, d - 1)
        if k < 0.6:
            return f"({a} {r.choice(['+%', '+%', '-%', '*%', '*%', '&', '|', '^'])} {b})"
        if k < 0.75:
            return f"({a} >> {r.choice([1, 1, 2, 4, 7, 8, BITS[u] // 2, BITS[u] - 1])})"
        if k < 0.82:
            return f"({a} {r.choice(['/', '%'])} {r.choice([2, 3, 5, 9, 10, 100, 255])})"
        if k < 0.9:
            return f"{r.choice(['min', 'max'])}({a}, {r.choice([b, '0' + u, '1' + u, '255' + u, '127' + u])})"
        return f"(if {a} {r.choice(['<', '>', '==', '<=', '!='])} {b} {{ {self.widened(u, t, d - 1)} }} else {{ {self.widened(u, t, 0)} }})"

    def easy(self, t, d):
        r = self.r
        a = self.leaf(t)
        if t == "bool":
            u = self.pick()
            return a if u == t else f"({self.leaf(u)} {r.choice(['<', '>', '==', '!='])} {self.leaf(u)})"
        k = r.random()
        if k < 0.15:
            u = self.pick()
            return a if u in (t, "bool") else f"({self.leaf(u)} as {t})"
        if k < 0.25:
            u = self.pick()
            how = f"{self.leaf(u)} {r.choice(['<', '>', '==', '!=', '<=', '>='])} {self.leaf(u)}" if u != "bool" else self.leaf(u)
            return f"(if {how} {{ {a} }} else {{ {self.leaf(t)} }})"
        b = self.leaf(t) if d < 2 or r.random() < 0.6 else self.easy(t, d - 1)
        if t in FLOATS:
            return f"({a} {r.choice('+-*')} {b})"
        if k < 0.35:
            return f"{r.choice(['min', 'max'])}({a}, {b})"
        if k < 0.45:
            return f"({a} {r.choice(['<<', '>>'])} {r.randrange(BITS[t])})"
        return f"({a} {r.choice(['+%', '+%', '-%', '*%', '&', '|', '^', '+|', '-|'])} {b})"

    def expr(self, t, d):
        r = self.r
        if d <= 0 or r.random() < 0.15:
            return self.leaf(t)
        if self.simple and r.random() < 0.9:
            return self.easy(t, d)
        if t in INTS and r.random() < 0.12:
            narrow = [x for x in self.types if x in INTS and SIZE[x] < 8]
            if narrow:
                n = r.choice(narrow)
                u = r.choice([x for x in INTS if SIZE[x] > SIZE[n]])
                return f"({self.widened(u, n, d)} as {t})"
        if t == "bool":
            return self.cond(d)
        k = r.random()
        if k < 0.14:
            u = self.pick()
            if u in ("bool", t):
                return self.leaf(t)
            return f"({self.expr(u, d - 1)} as {t})"
        if k < 0.24:
            return f"(if {self.cond(d - 1)} {{ {self.expr(t, d - 1)} }} else {{ {self.expr(t, d - 1)} }})"
        if k < 0.32:
            a, b = self.expr(t, d - 1), self.expr(t, d - 1)
            return f"({a} {r.choice(['+', '*'])} {b})" if t in FLOATS and r.random() < 0.3 else f"{r.choice(['min', 'max'])}({a}, {b})" if t not in FLOATS else f"(if {a} {r.choice(['<', '>', '<=', '>='])} {b} {{ {a} }} else {{ {b} }})"
        if t in FLOATS:
            if k < 0.42:
                return f"{self.expr(t, d - 1)}.{r.choice(['abs', 'floor', 'ceil', 'trunc', 'sqrt', 'round_even'])}()"
            if k < 0.46:
                return f"{self.expr(t, d - 1)}.mul_add({self.expr(t, d - 1)}, {self.expr(t, d - 1)})"
            if k < 0.5:
                return f"(-{self.expr(t, d - 1)})"
            return f"({self.expr(t, d - 1)} {r.choice(['+', '-', '*', '+', '-', '*', '/'])} {self.expr(t, d - 1)})"
        if k < 0.42:
            by = r.choice([0, 1, 1, 2, 3, 4, 7, BITS[t] // 2, BITS[t] - 1])
            return f"({self.expr(t, d - 1)} {r.choice(['<<', '>>', '>>'])} {by})"
        if k < 0.46:
            return f"({self.expr(t, d - 1)} >> ({self.expr(t, d - 1)} as u32 & {BITS[t] - 1}))"
        if k < 0.52:
            by = r.choice([2, 3, 5, 7, 10, 16, 60, 100, 127])
            return f"({self.expr(t, d - 1)} {r.choice(['/', '%'])} {by}{t})"
        if k < 0.57:
            return r.choice([f"{self.expr(t, d - 1)}.count_ones() as {t}", f"(~{self.expr(t, d - 1)})", f"{self.expr(t, d - 1)}.leading_zeros() as {t}", f"{self.expr(t, d - 1)}.trailing_zeros() as {t}", f"{self.expr(t, d - 1)}.swap_bytes()", f"{self.expr(t, d - 1)}.rotate_left({r.randrange(BITS[t])})", f"{self.expr(t, d - 1)}.saturating_mul({self.expr(t, d - 1)})", f"{self.expr(t, d - 1)}.abs_diff({self.expr(t, d - 1)}) as {t}"]).join("()")
        if self.may_stop and k < 0.75:
            return f"({self.expr(t, d - 1)} {r.choice(['+', '-', '*', '+'])} {self.expr(t, d - 1)})"
        return f"({self.expr(t, d - 1)} {r.choice(['+%', '+%', '-%', '*%', '&', '|', '^', '+|', '-|'])} {self.expr(t, d - 1)})"

    def cond(self, d):
        r = self.r
        if self.simple and r.random() < 0.8:
            t = self.pick()
            return f"{self.leaf(t)} {r.choice(['<', '>', '<=', '>=', '==', '!='])} {self.leaf(t)}" if t != "bool" else self.leaf(t)
        k = r.random()
        if d > 0 and k < 0.2:
            return f"({self.cond(d - 1)} {r.choice(['&&', '||'])} {self.cond(d - 1)})"
        if k < 0.25:
            return self.leaf("bool")
        t = self.pick()
        a = self.expr(t, d - 1)
        if t in INTS and k < 0.4:
            return f"{a} & {r.choice([1, 1, 2, 4, 6, 64])} {r.choice(['==', '!='])} 0"
        return f"{a} {r.choice(['<', '>', '<=', '>=', '==', '!='])} {self.leaf(t)}"

    def reduction(self):
        r = self.r
        k = r.randrange(12)
        t = self.pick()
        if t == "bool":
            t = "u32"
        d = r.choice([0, 0, 1] if self.simple else [0, 1, 1, 2])
        n = self.fresh("s")
        self.kinds.append(f"reduction{k}")
        if k < 3:
            w = t if t in FLOATS else r.choice([x for x in INTS if SIZE[x] >= SIZE[t]])
            self.vars.append((n, w, "0" if w in INTS else "0.0"))
            e = f"({self.expr(t, d)} as {w})" if w != t else self.expr(t, d)
            op = r.choice(["+", "+", "-"]) if w in FLOATS else r.choice(["+%", "+%", "+%", "-%", "^", "|"])
            return [f"{n} = {n} {op} {e}"] if r.random() < 0.8 else [f"if {self.cond(1)} {{ {n} = {n} {op} {e} }}"]
        if k == 3:
            w = r.choice(["usize", "u32", "i32", "u8", "u64", "i64", "u16"])
            self.vars.append((n, w, "0"))
            return [f"if {self.cond(r.choice([0, 1, 2]))} {{ {n} +%= {r.choice([1, 1, 1, 3])} }}"]
        if k in (4, 5):
            less = r.choice(["<", ">", "<=", ">="])
            start = self.number(t)
            self.vars.append((n, t, start))
            e = self.expr(t, d)
            if t in INTS and r.random() < 0.4:
                return [f"{n} = {r.choice(['min', 'max'])}({n}, {e})"]
            x = self.fresh("x")
            return [f"let {x} = {e}", f"if {x} {less} {n} {{ {n} = {x} }}"]
        if k == 6:
            at = self.fresh("at")
            w = r.choice(["usize", "u32", "i64"])
            self.vars += [(n, t, self.number(t)), (at, w, "0")]
            x = self.fresh("x")
            return [f"let {x} = {self.expr(t, d)}", f"if {x} {r.choice(['<', '>', '<=', '>='])} {n} {{", f"    {n} = {x}", f"    {at} = i as {w}", "}"]
        if k == 7:
            self.vars.append((n, "bool", r.choice(["true", "false"])))
            return [f"{n} = {n} {r.choice(['&&', '||'])} {self.cond(1)}"] if r.random() < 0.5 else [f"if {self.cond(1)} {{ {n} = {r.choice(['true', 'false', '!' + n])} }}"]
        if k == 8:
            u = r.choice(INTS)
            self.vars.append((n, u, self.number(u)))
            e = self.expr(u, 1)
            return [f"{n} = {r.choice([f'{n} *% 31 +% {e}', f'{n} *% {e}', f'{n} +| {e}', f'{n} -| {e}', f'({n} ^ {e}) *% 13', f'{n} & {e}', f'{n}.rotate_left(5) ^ {e}'])}"]
        if k == 9:
            self.vars.append((n, "usize", "0"))
            return [f"if {self.cond(1)} {{ {n} = i }}"]
        if k == 10:
            u = r.choice(INTS)
            s = self.slice(changes=True, ty=u, stride=1)
            self.vars.append((n, u, self.number(u)))
            how = r.choice([f"{n} +% {self.expr(u, 1)}", f"max({n}, {self.expr(u, 1)})", f"min({n}, {self.expr(u, 0)})", f"{n} ^ {self.expr(u, 1)}"])
            return [f"{n} = {how}", f"{s.name}[i] = {n}"]
        u = r.choice(["u32", "u64", "u16", "u8"])
        self.vars.append((n, u, "0"))
        c = self.cond(1)
        return [f"{n} = {n} << 1 | (if {c} {{ 1 }} else {{ 0 }})"] if r.random() < 0.5 else [f"{n} = {n} >> 1 | (if {c} {{ {1 << BITS[u] - 1} }} else {{ 0 }})"]

    def store(self):
        r = self.r
        if r.random() < self.tabled * 3:
            self.kinds.append("local")
            t = "bool" if r.random() < 0.15 else self.pick()
            return [f"{self.local(t)} = {self.expr(t, 2)}"]
        s = self.slice(changes=True, fields=True)
        k = r.random()
        if s.record:
            self.kinds.append("record")
            some = [r.choice(s.record.fields) for _ in range(r.randrange(1, 4))] if k < 0.7 else s.record.fields
            lines = [f"{self.at(s, t)} = {self.expr(t, r.choice([0, 1, 2]))}" for t in some]
            return lines if r.random() < 0.7 else [f"if {self.cond(1)} {{", *["    " + l for l in lines], "}"]
        if k < 0.6:
            self.kinds.append("store")
            lines = [f"{self.at(s)} = {self.expr(s.ty, r.choice([1, 2, 2, 3]))}"]
            if s.stride > 1:
                lines = [f"{s.name}[i * {s.stride} + {j}] = {self.expr(s.ty, 1)}" for j in range(s.stride) if r.random() < 0.8] or lines
            return lines
        if k < 0.8:
            self.kinds.append("store under a condition")
            other = [f"{self.at(s)} = {self.expr(s.ty, 1)}"] if r.random() < 0.3 else None
            return [f"if {self.cond(r.choice([0, 1, 2]))} {{", f"    {self.at(s)} = {self.expr(s.ty, 2)}"] + (["} else {", "    " + other[0]] if other else []) + ["}"]
        if k < 0.88 and s.stride == 1:
            self.kinds.append("compact")
            n = self.fresh("o")
            self.vars.append((n, "usize", "0"))
            e = self.expr(s.ty, 1)
            return [f"{s.name}[{n}] = {e}", f"if {self.cond(1)} {{ {n} += 1 }}"] if r.random() < 0.5 else [f"if {self.cond(1)} {{", f"    {s.name}[{n}] = {e}", f"    {n} += 1", "}"]
        self.kinds.append("scatter")
        t = r.choice(INTS)
        u = s.ty
        i = f"(({self.expr(t, 1)} as u64 % {s.name}.len as u64) as usize)"
        if u in INTS:
            return [f"{s.name}[{i}] +%= {self.expr(u, 0)}"]
        return [f"{s.name}[{i}] = {self.expr(u, 0)}"]

    def leave(self):
        r = self.r
        c = self.cond(r.choice([0, 0, 1]))
        self.kinds.append("leave")
        k = r.random()
        if k < 0.6:
            n = self.fresh("found")
            self.vars.append((n, "usize", "1000000"))
            return [f"if {c} {{", f"    {n} = i", "    break", "}"]
        if k < 0.8:
            return [f"if {c} {{ break }}"]
        return [f"if {c} {{ {'continue' if self.plain else 'break'} }}"]

    def inner(self):
        r = self.r
        self.kinds.append("nest")
        self.quick = False
        m = r.choice(["3", "4", "8", "5", "16", "m", "m", "m", "i", "(i % 7)"])
        t = self.pick()
        t = "i32" if t == "bool" else t
        j = self.fresh("j")
        n = self.fresh("t")
        s = self.slice(ty=t, stride=1)
        plus = "+" if t in FLOATS else "+%"
        w = r.choice([f"{s.name}[({j} * {r.choice([1, 1, 2, 3])} + i) % {s.name}.len]", f"({j} as {t})", self.expr(t, 1)])
        lines = [f"var {n}: {t} = {self.number(t)}", f"for {j} in 0..{m} {{", f"    {n} = {n} {plus} {w} {'*' if t in FLOATS else '*%'} {self.leaf(t)}", "}"]
        k = r.random()
        if k < 0.5:
            o = self.slice(changes=True, ty=t, stride=1)
            return lines + [f"{o.name}[i] = {n}"]
        v = self.fresh("s")
        self.vars.append((v, t, "0" if t in INTS else "0.0"))
        return lines + [f"{v} = {v} {plus} {n}"]

    def table(self):
        r = self.r
        self.kinds.append("gather")
        t, u = self.pick(), r.choice(INTS)
        s = self.slice(ty=t, stride=1)
        x = self.fresh("g")
        e = self.expr(u, 1)
        lines = [f"""let {x} = {s.name}[{r.choice([f"(({e}) as u64 % {s.name}.len as u64) as usize", f'i / {r.choice([2, 3, 4, 8])}', f'i >> {r.choice([1, 2, 3])}', 'n - 1 - i'])}]"""]
        self.locals.append((x, t))
        return lines

    def make(self):
        r = self.r
        self.low = 0
        self.shape = r.choices(["for", "while", "down", "reversed", "narrow", "step"], [50, 14, 10, 6, 12, 8])[0]
        self.plain = self.shape in ("for", "reversed", "narrow")
        body = []
        for _ in range(r.choice([1, 1, 1, 1, 2] if self.simple else [1, 1, 1, 2, 2, 3])):
            k = r.random() * (4 if self.simple else 1)
            if k < 0.2:
                t = self.pick()
                e = self.expr(t, 2)
                x = self.fresh("x")
                body.append(f"let {x} = {e}")
                self.locals.append((x, t))
            elif k < 0.28:
                body += self.table()
            elif k < 0.38:
                body += self.leave()
            elif k < 0.48:
                body += self.inner()
            if r.random() < 0.55:
                body += self.reduction()
            else:
                body += self.store()
        if not self.slices:
            self.slice()
        if not self.vars and not any(s.changes for s in self.slices):
            body += self.reduction()
        low = self.low
        step = r.choice([1, 2, 3, 4, 5, 8]) if self.shape == "step" else 1
        body = ["    " + l for l in body]
        limit = "n"
        if self.shape == "for":
            how = r.random()
            head = [f"for i in {low}..{limit} {{" if how < 0.9 else f"for i in {low}usize..={limit} -% 1 {{"] + body + ["}"]
            if how >= 0.9:
                head = [f"if {limit} > 0 {{"] + ["    " + l for l in head] + ["}"]
        elif self.shape == "reversed":
            head = [f"for i in ({low}..{limit}).rev() {{"] + body + ["}"]
        elif self.shape == "step":
            how = r.random()
            head = [f"for i in ({low}..{limit}).step_by({step}) {{"] + body + ["}"] if how < 0.4 else [f"var i = {low}usize", f"while i < {limit} {{"] + body + [f"    i += {step}", "}"]
        elif self.shape == "while":
            head = [f"var i = {low}usize", f"while i {r.choice(['<', '!='])} {limit} {{" if low == 0 else f"while i < {limit} {{"] + body + ["    i += 1", "}"]
        elif self.shape == "down":
            head = [f"var i = {limit}", f"while i > {low} {{", "    i -= 1"] + body + ["}"]
        else:
            w = r.choice(["u32", "i32", "u16", "i64", "i16", "u64"])
            top = (1 << (BITS[w] - (w[0] == "i"))) - 1
            if r.random() < 0.5:
                head = [f"for turned in {low}{w}..n as {w} {{", "    let i = turned as usize"] + body + ["}"]
            else:
                if r.random() < 0.4:
                    self.first = low
                    return [f"let base = {w}.MAX - (n as {w} - 1)", f"for turned in base + {low}..={w}.MAX {{", "    let i = (turned - base) as usize"] + body + ["}"]
                far = r.choice([top - 300, top - 300, top // 2])
                head = [f"let base = {far}{w}", f"for turned in base + {low}..base + n as {w} {{", f"    let i = (turned - base) as usize"] + body + ["}"]
        self.first = low
        return head

    def text(self):
        head = self.make()
        self.rets = [(n, t) for n, t, _ in self.vars]
        ps = [f"{'mut ' if s.changes else ''}{s.name}: [{s.record.name if s.record else s.ty}]" for s in self.slices] + ["n: usize", "m: usize"] + [f"{n}: {t}" for n, t in self.scalars]
        lines = [] if self.r.random() < 0.1 else ["@noinline"]
        lines.append(f"fn {self.name}({', '.join(ps)}) -> u64 {{")
        lines.append(f"    if n < {max(1, self.first)} {{ return 5 }}") if self.first or any(".MAX - (n as" in l for l in head) else None
        if self.r.random() < 0.12:
            times = self.r.choice([1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 33, 64, 100])
            lines += [f"    if n < {times} {{ return 6 }}", f"    let n = {times}usize"]
            self.first = 0 if self.first <= times else self.first
            if self.first:
                lines.append(f"    if n < {self.first} {{ return 5 }}")
        known = self.r.random()
        if known < 0.3:
            for s in self.slices:
                if s.stride == 1:
                    lines.append(f"    let {s.name} = {'mut ' if s.changes else ''}{s.name}[0..n + {s.high}]")
        lines += [f"    var {n}: {t} = {x}" for n, t, x in self.vars]
        lines += [f"    var {n}: [{t}; {size}] = [{self.number(t)}; {size}]" for n, t, size in self.tables]
        lines += ["    " + l for l in head]
        lines.append("    var h = 1u64")
        lines += [f"    h = fold_{t}({n}, h)" for n, t, _ in self.tables]
        lines += [f"    h = mix(h, {bits_of(t, n)})" for n, t in self.rets]
        lines += ["    h", "}", ""]
        return "\n".join(lines)

    def calls(self, lengths, ways):
        r = self.r
        out = [f"    var h_{self.name} = 0u64", f"    for n in [{', '.join(f'{n}usize' if k == 0 else str(n) for k, n in enumerate(lengths))}] {{", f"        for way in 0u32..{ways} {{", "            if n > 1000 && way != 4 && way != 1 { continue }", f"            let seed = (n as u64 *% 77 +% way as u64 *% 1000003 +% {r.randrange(1, 1 << 40)}) | 1"]
        args, folds = [], []
        for k, s in enumerate(self.slices):
            last = "true" if r.random() < 0.7 else "false"
            count = f"n * {s.stride} + {s.high}" if s.stride > 1 or s.high else "n"
            named = s.record.name if s.record else s.ty
            out.append(f"            let {s.name} = mut p{k}.mine<{named}>({count}, size_of<{named}>(), {last})")
            out.append(f"            fill_{named}(mut {s.name}, seed *% {2 * r.randrange(1 << 30) + 1}, {r.choice(['way', 'way', '(way + 1) % 4', '(way + 3) % 4'])})")
            args.append(f"{'mut ' if s.changes else ''}{s.name}")
            if s.changes:
                folds.append(f"            h_{self.name} = fold_{named}({s.name}, h_{self.name})")
        args += ["n", f"n % {r.choice([1, 5, 9, 20] if self.shape != 'grid' else [3, 9, 20, 33, 47])}"]
        for n, t in self.scalars:
            x = f"turn(seed +% {r.randrange(99)})"
            args.append(f"({x} & 1 == 1)" if t == "bool" else f"(({x} >> 20) as {t} {'& 15' if t in INTS else '*'} {'' if t in INTS else '0.001' + t})" if r.random() < 0.6 else f"(({x} >> 9) as {t})")
        out.append(f"            h_{self.name} = mix(h_{self.name}, {self.name}({', '.join(args)}))")
        out += folds + ["            if every { Out.println(\"" + self.name + " {n} {way} {h_" + self.name + ":x}\") }", "        }", "    }", f"    Out.println(\"{self.name} \\{{h_{self.name}:x}}\")".replace("\\{", "{")]
        return "\n".join(out)


Classic.calls = Loop.calls
ROOM = 8192
SENTINELS = """
while a.add(i).load() != k { i += 1 }
---
while i < limit && a.add(i).load() != k { i += 1 }
---
while a.add(i).load() == b.add(i).load() && a.add(i).load() != k { i += 1 }
---
while a.add(i).load() != k { s = s *% 31 +% a.add(i).load(); i += 1 }
---
while a.add(i).load() != k { s +%= a.add(i).load(); i += 1 }
---
while a.add(i).load() != k { if a.add(i).load() > 7 { s +%= 1 }; i += 1 }
---
while a.add(i).load() != k { b.add(i).store(a.add(i).load() +% 1); i += 1 }
---
loop { let x = a.add(i).load(); b.add(i).store(x); if x == k { break }; i += 1 }
---
for j in 0..limit { let x = a.add(j).load(); if x == k { i = j; break }; s = max(s, x) }
---
for j in 0..limit { if a.add(j).load() == k { i = j; break }; b.add(j).store(b.add(j).load() ^ a.add(j).load()) }
---
for j in 0..limit { if a.add(j).load() == k { i = j; break }; if b.add(j).load() == a.add(j).load() { s +%= 1 } }
---
for j in 0..limit { if a.add(j).load() == k || b.add(j).load() == 77 { i = j; break } }
---
for j in 0..limit { let x = a.add(j).load(); if x == k { i = j; break }; s +%= c.add(j).load() }
---
while true { if a.add(i).load() == k { break }; if a.add(i + 1).load() == k { i += 1; break }; i += 2 }
---
while a.add(2 * i).load() != k { s +%= a.add(2 * i + 1).load(); i += 1 }
""".strip().split("\n---\n")


class Sentinel(Loop):
    def __init__(self, r, name):
        super().__init__(r, name, False)
        self.ty = r.choice(INTS)
        self.body = r.choice(SENTINELS)
        self.shape = "sentinel"

    def text(self):
        t = self.ty
        lines = ["@noinline", f"fn {self.name}(a: ptr<{t}>, b: ptr<{t}>, c: ptr<{t}>, limit: usize, k: {t}) -> u64 {{", "    var i = 0usize", f"    var s: {t} = 0"]
        return "\n".join(lines + ["    " + self.body, "    mix(mix(3, s as u64), i as u64)", "}", ""])

    def calls(self, lengths, ways):
        r, t, h = self.r, self.ty, f"h_{self.name}"
        end = r.choice(["0", "7", f"{t}.MAX", f"{t}.MIN", "1"])
        two = "2 * i" in self.body
        out = [f"    var {h} = 0u64", f"    for n in [{', '.join(f'{n}usize' if k == 0 else str(n) for k, n in enumerate(x for x in lengths if x < 1000))}] {{", f"        for way in 0u32..{ways} {{", f"            let seed = (n as u64 *% 77 +% way as u64 *% 1000003 +% {r.randrange(1, 1 << 40)}) | 1"]
        for k, name in enumerate("abc"):
            count = "2 * n + 1" if two else "n + 1"
            out += [f"            let {name} = mut p{k}.mine<{t}>({count}, size_of<{t}>(), true)", f"            fill_{t}(mut {name}, seed *% {r.choice([1, 1, 3, 77])}, way)"]
        out += ["            for j in 0..a.len { if a[j] == " + end + " { a[j] = 5; b[j] = 5 } }", f"            a[a.len - 1] = {end}", f"            let limit = {r.choice(['n + 1', 'usize.MAX', 'n + 1 + seed as usize % 1000', '1usize << 30'])}"]
        out += [f"            {h} = mix({h}, {self.name}(slice_ptr(a), slice_ptr(b), slice_ptr(c), limit, {end}))", f"            {h} = fold_{t}(b, {h})", "            if every { Out.println(\"" + self.name + " {n} {way} {" + h + ":x}\") }", "        }", "    }", "    Out.println(\"" + self.name + " {" + h + ":x}\")"]
        return "\n".join(out)


class Grid(Loop):
    def __init__(self, r, name):
        super().__init__(r, name, False)
        self.quick, self.records, self.tabled, self.bent = False, 0, 0, 0
        self.shape = "grid"
        self.low = 0
        self.three = r.random() < 0.25

    def slice(self, changes=False, ty=None, stride=None, fields=False):
        r = self.r
        old = [s for s in self.slices if s.ty == ty and (s.changes or not changes)]
        if old and (r.random() < 0.5 or len(self.slices) > 5):
            return r.choice(old)
        s = Slice("abcdefgjklopqrstuvw"[len(self.slices)], ty, changes, 1, 0, 0)
        self.slices.append(s)
        return s

    def at(self, s, ty=None):
        whole = ["y * w + x", "y * w + x", "x * h + y", "x", "y", "y * w", "x + y"]
        if self.three:
            whole += ["(y * w + x + z) % n", "x * h + y", "z", "z"]
        if self.level < 2:
            whole = ["y", "y", "y * w", "y * w + w - 1"]
        return f"{s.name}[{self.r.choice(whole)}]"

    def leaf(self, t):
        r = self.r
        named = [n for n, x in self.locals if x == t]
        if named and r.random() < 0.3:
            return r.choice(named)
        k = r.random()
        if t != "bool" and k < 0.06:
            return f"({'x' if self.level > 1 else 'y'} as {t})"
        if k < 0.12 and t != "bool":
            return self.number(t)
        if k < 0.2:
            same = [n for n, x in self.scalars if x == t]
            if not same:
                self.scalars.append((self.fresh("k"), t))
            return r.choice([n for n, x in self.scalars if x == t])
        return self.at(self.slice(ty=t))

    def text(self):
        r = self.r
        t = r.choice([x for x in self.types if x != "bool"])
        plus = "+" if t in FLOATS else "+%"
        times = "*" if t in FLOATS else "*%"
        self.vars, self.level = [], 1
        inner, before, after = [], [], []
        if r.random() < 0.6:
            s = self.fresh("s")
            before.append(f"var {s}: {t} = {r.choice([self.number(t), self.leaf(t)])}")
            self.level = 2
            term = r.choice([f"{self.leaf(t)} {times} {self.leaf(t)}", self.expr(t, 1), self.leaf(t)])
            if r.random() < 0.75:
                inner.append(f"{s} = {s} {plus} {term}")
            else:
                inner.append(f"let x9 = {term}")
                inner.append(f"if x9 {r.choice('<>')} {s} {{ {s} = x9 }}")
            self.level = 1
            if r.random() < 0.7:
                after.append(f"{self.slice(changes=True, ty=t).name}[y] = {s}")
            else:
                whole = self.fresh("s")
                self.vars.append((whole, t, "0" if t in INTS else "0.0"))
                after.append(f"{whole} = {whole} {plus} {s}")
        if not inner or r.random() < 0.3:
            if r.random() < 0.4:
                self.level = 1
                f = self.fresh("f")
                before.append(f"let {f} = {self.leaf(t)}")
                self.locals.append((f, t))
            self.level = 2
            o = self.slice(changes=True, ty=t)
            where = r.choice(["y * w + x", "y * w + x", "y * w + x", "x * h + y", "x", "y"])
            new = r.choice([f"{o.name}[{where}] {plus} {self.leaf(t)} {times} {self.leaf(t)}", self.expr(t, 2), self.leaf(t)])
            one = f"{o.name}[{where}] = {new}"
            inner.append(f"if {self.cond(1)} {{ {one} }}" if r.random() < 0.2 else one)
        if r.random() < 0.15:
            self.level = 2
            inner.append(f"if {self.cond(0)} {{ break }}")
        columns = r.choice(["0..w"] * 8 + ["0..min(y, w)", "0..min(y + 1, w)", "min(y, w)..w", "1..w", "0..min(4, w)", "0..min(8, w)"])
        rows = r.choice(["0..h"] * 6 + ["1..h", "(0..h).rev()"])
        if self.three:
            inner = ["for z in 0..{} {{".format(r.choice(["2", "3", "4", "m", "8"]))] + ["    " + l for l in inner] + ["}"]
        turned = r.random() < 0.2 and not before and not after
        body = [f"for x in {'0..w' if turned else columns} {{"] + ["    " + l for l in inner] + ["}"]
        if turned:
            body = [f"for x in 0..w {{", f"    for y in {rows} {{"] + ["        " + l for l in inner] + ["    }", "}"]
        else:
            body = [f"for y in {rows} {{"] + ["    " + l for l in before + body + after] + ["}"]
        ps = [f"{'mut ' if s.changes else ''}{s.name}: [{s.ty}]" for s in self.slices] + ["n: usize", "m: usize"] + [f"{a}: {b}" for a, b in self.scalars]
        wide = r.choice(["m + 1", "m + 1", "m + 1", "16", "4", "(m / 8 + 1) * 8"])
        lines = [] if r.random() < 0.1 else ["@noinline"]
        lines += [f"fn {self.name}({', '.join(ps)}) -> u64 {{", f"    let w = {wide}", "    if n < 4 || n / w < 2 { return 4 }", "    let h = n / w", "    if w + h > n + 1 { return 7 }"]
        lines += [f"    var {a}: {b} = {c}" for a, b, c in self.vars] + ["    " + l for l in body]
        return "\n".join(lines + ["    var out = 1u64"] + [f"    out = mix(out, {bits_of(b, a)})" for a, b, _ in self.vars] + ["    out", "}", ""])

    def calls(self, lengths, ways):
        r = self.r
        return super().calls([1, 9, *sorted(r.sample(range(16, 700), 9))], ways)


class Abreast(Loop):
    def __init__(self, r, name):
        super().__init__(r, name, False)
        self.records = 0
        self.tabled = 0
        self.shape = "abreast"
        self.lanes = r.choice([2, 2, 3, 4, 4, 4, 4, 8, 8, 16])

    def rows(self, t):
        fit = [s for s in self.slices if s.ty == t and not s.record]
        if fit and self.r.random() < 0.6:
            return self.r.choice(fit)
        s = Slice("abcdefgjklopqrstuvwxyz"[len(self.slices)], t, False, self.lanes, 0, 0)
        self.slices.append(s)
        return s

    def order(self):
        r, n = self.r, self.lanes
        k = r.random()
        if k < 0.55:
            return list(range(n))
        if k < 0.65:
            return list(range(n))[::-1]
        if k < 0.75:
            return [r.randrange(n)] * n
        if k < 0.85:
            by = r.randrange(n)
            return [(j + by) % n for j in range(n)]
        return [r.randrange(n) for _ in range(n)]

    def place(self, s, j):
        base = "i" if s.stride == 1 else f"i * {s.stride}"
        return f"{s.name}[{base} + {j}]" if j else f"{s.name}[{base}]"

    def tree(self, t, d):
        r, n = self.r, self.lanes
        k = r.random()
        if t == "bool" and d and k > 0.1:
            u = r.choice([x for x in self.types if x != "bool"]) if k < 0.7 else t
            a, b = self.tree(u, d - 1), self.tree(u, d - 1)
            how = r.choice(["&&", "||", "!=", "=="] if u == t else ["<", ">=", "==", "!=", ">"])
            return [f"({a[j]} {how} {b[j]})" for j in range(n)]
        if d == 0 or k < 0.1:
            if self.state and self.state[1] == t and r.random() < 0.4:
                return [f"{self.state[0]}{j}" for j in self.order()]
            if k < 0.25:
                return [self.number(t)] * n if r.random() < 0.5 else [self.number(t) for _ in range(n)]
            if r.random() < 0.1:
                return [self.leaf(t)] * n
            s = self.rows(t)
            return [self.place(s, j) for j in self.order()]
        a = self.tree(t, d - 1)
        if k < 0.2:
            u = r.choice([x for x in self.types if x != "bool"])
            return [f"({x} as {t})" for x in self.tree(u, d - 1)]
        b = self.tree(t, d - 1)
        if k < 0.3:
            how = r.choice(["<", ">", "==", "<=", "!="])
            x, y = self.tree(t, 0), self.tree(t, 0)
            return [f"(if {a[j]} {how} {b[j]} {{ {x[j]} }} else {{ {y[j]} }})" for j in range(n)]
        if t in INTS and k < 0.45:
            same = r.randrange(BITS[t])
            by = [same if r.random() < 0.8 else r.randrange(BITS[t]) for _ in range(n)] if r.random() < 0.3 else [same] * n
            how = r.choice(["({} << {})", "({} >> {})", "{}.rotate_left({})"])
            return [how.format(a[j], by[j]) for j in range(n)]
        if t in INTS and k < 0.5:
            how = r.choice(["min({}, {})", "max({}, {})", "({}.abs_diff({}) as T)", "({} +| {})", "({} -| {})"]).replace("T", t)
            return [how.format(a[j], b[j]) for j in range(n)]
        ops = ["+", "-", "*", "/"] if t in FLOATS else ["+%", "-%", "*%", "&", "|", "^"]
        op = r.choice(ops)
        other = r.choice(ops)
        out = []
        for j in range(n):
            x, y = (b[j], a[j]) if r.random() < 0.15 and op in ("+", "*", "+%", "*%", "&", "|", "^") else (a[j], b[j])
            out.append(f"({x} {other if other in ops[:2] and op in ops[:2] and j % 2 else op} {y})")
        return out

    def text(self):
        r, n = self.r, self.lanes
        t = r.choice([x for x in self.types if x != "bool"])
        self.state, self.low, lines = None, 0, []
        ending = []
        if r.random() < 0.4:
            self.state = (self.fresh("z") + "_", t)
            lines += [f"    var {self.state[0]}{j}: {t} = {self.number(t)}" for j in range(n)]
            ending = [f"    h = mix(h, {bits_of(t, f'{self.state[0]}{j}')})" for j in range(n)]
        body = []
        for _ in range(r.choice([1, 1, 2, 3])):
            u = r.choice([t, t, *[x for x in self.types if x != "bool"]]) if r.random() < 0.9 else "bool"
            whole = self.tree(u, r.choice([1, 2, 2, 3]))
            if r.random() < 0.6:
                x = self.fresh("x")
                body += [f"let {x}_{j} = {whole[j]}" for j in range(n)]
                whole = [f"{x}_{j}" for j in range(n)]
            if self.state and u == t and r.random() < 0.6:
                body += [f"{self.state[0]}{j} = {whole[j]}" for j in range(n)]
                continue
            s = self.rows(u)
            s.changes = True
            turn = self.order()
            turn = turn if len(set(turn)) == n else list(range(n))
            some = [j for j in range(n) if r.random() < 0.95] or [0]
            body += [f"{self.place(s, turn[j])} = {whole[j]}" for j in some]
        self.vars = []
        once = r.random() < 0.3
        lines += [f"    if n < {self.low + 1} {{ return 2 }}", "    let i = n - 1"] + ["    " + l for l in body] if once else [f"    for i in {self.low}..n {{"] + ["        " + l for l in body] + ["    }"]
        if not self.slices:
            self.rows(t)
        ps = [f"{'mut ' if s.changes else ''}{s.name}: [{s.ty}]" for s in self.slices] + ["n: usize", "m: usize"] + [f"{a}: {b}" for a, b in self.scalars]
        return "\n".join(["@noinline", f"fn {self.name}({', '.join(ps)}) -> u64 {{"] + lines + ["    var h = 1u64"] + ending + ["    h", "}", ""])


class Raw(Loop):
    def __init__(self, r, name):
        super().__init__(r, name, False)
        self.floats = False
        self.records = 0
        self.tabled = 0
        base = r.choice(INTS)
        self.types = [base] * 6 + ([r.choice(INTS)] if r.random() < 0.4 else [])
        self.known = False

    def slice(self, changes=False, ty=None, stride=None, fields=False):
        ty = ty or self.pick()
        old = [s for s in self.slices if s.ty == ty and (stride is None or s.stride == stride)]
        if old and (self.r.random() < 0.4 or len(self.slices) > 5):
            s = self.r.choice(old)
            s.changes = s.changes or changes
            return s
        s = Slice("abcdefgjklopqrstuvwxyz"[len(self.slices)], ty, changes, stride or self.r.choice([1] * 8 + [2, 3, 4]), 0, 0)
        self.slices.append(s)
        return s

    def leaf(self, t):
        return super().leaf("u8") + " > 9" if t == "bool" else super().leaf(t)

    def text(self):
        lines = super().text().split("\n")
        at = next(k for k, l in enumerate(lines) if l.startswith("fn "))
        rest = lines[at].split(", n: usize", 1)[1]
        lines[at] = f"fn {self.name}({', '.join(f'{s.name}: ptr<{s.ty}>, len_{s.name}: usize' for s in self.slices)}, n: usize{rest}"
        names = {s.name for s in self.slices}
        kept = [l for l in lines[at + 1 :] if not (l.startswith("    let ") and "[0..n + " in l)]
        return "\n".join(lines[: at + 1] + [raw(l, names) for l in kept])

    def calls(self, lengths, ways):
        r = self.r
        h = f"h_{self.name}"
        out = [f"    var {h} = 0u64", f"    for n in [{', '.join(f'{n}usize' if k == 0 else str(n) for k, n in enumerate(x for x in lengths if x < 100))}] {{", f"        for way in 0u32..{ways} {{", f"            let seed = (n as u64 *% 77 +% way as u64 *% 1000003 +% {r.randrange(1, 1 << 40)}) | 1", f"            let all = mut p0.mine<u8>({ROOM}, 1, true)", f"            fill_u8(mut all, seed, way % {ways})", f"            let end = slice_ptr(all).address() + {ROOM}"]
        args = []
        for s in self.slices:
            near = [f"(seed % {r.choice([3, 9, 20, 70])}) as usize", str(r.choice([0, 0, 1, 2, 3, 4, 8, 16, 32])), "0", "n", f"n * {s.stride}", "way as usize", f"way as usize * {r.choice([1, 2, 3, 5, 8])}"]
            args += [f"int_to_ptr<{s.ty}>(end - (n * {s.stride} + {s.high} + {r.choice(near)}) * {SIZE[s.ty]})", f"n * {s.stride} + {s.high}"]
        args += ["n", f"n % {r.choice([1, 5, 9, 20])}"]
        for n, t in self.scalars:
            args.append(f"(turn(seed +% {r.randrange(99)}) >> 9) as {t}" if t != "bool" else "seed & 2 == 0")
        out += [f"            {h} = mix({h}, {self.name}({', '.join(args)}))", f"            {h} = fold_u8(all, {h})", "            if every { Out.println(\"" + self.name + " {n} {way} {" + h + ":x}\") }", "        }", "    }", "    Out.println(\"" + self.name + " {" + h + ":x}\")"]
        return "\n".join(out)


def raw(line, names):
    out, k = "", 0
    while k < len(line):
        c = line[k]
        alone = c in names and not (k and (line[k - 1].isalnum() or line[k - 1] in "_."))
        if alone and line[k + 1 : k + 5] == ".len":
            out, k = out + f"len_{c}", k + 5
            continue
        if alone and line[k + 1 : k + 2] == "[":
            depth, j = 0, k + 1
            while True:
                depth += (line[j] == "[") - (line[j] == "]")
                j += 1
                if depth == 0:
                    break
            place = f"{c}.add({raw(line[k + 2 : j - 1], names)})"
            if line[j : j + 3] == " = ":
                return out + f"{place}.store({raw(line[j + 3 :], names)})"
            if line[j : j + 5] == " +%= ":
                return out + f"{place}.store({place}.load() +% {raw(line[j + 5 :], names)})"
            out, k = out + f"{place}.load()", j
            continue
        out, k = out + c, k + 1
    return out


def program(seed):
    r = random.Random(seed)
    loops = []
    for k in range(FUNCTIONS):
        own = random.Random(r.randrange(1 << 60))
        kind = own.random()
        loops.append(Classic(own, f"f{k}") if kind < 0.3 else Raw(own, f"f{k}") if kind < 0.43 else Sentinel(own, f"f{k}") if kind < 0.47 else Grid(own, f"f{k}") if kind < 0.55 else Abreast(own, f"f{k}") if kind < 0.65 else Loop(own, f"f{k}", k == FUNCTIONS - 1))
    texts, calls = {}, {}
    for l in loops:
        texts[l.name] = l.text()
        near = r.choice([4, 8, 16, 32, 64, 128])
        lengths = sorted({0, 1, 2, 3, near - 1, near, near + 1, 2 * near, 2 * near + 1, r.randrange(260), r.randrange(100), r.randrange(40), r.randrange(20), r.randrange(260)})
        if l.slices and l.quick and not any(s.record for s in l.slices) and r.random() < 0.3:
            lengths.append(min([(65536 // SIZE[s.ty] - s.high) // s.stride for s in l.slices]) - r.randrange(200))
        calls[l.name] = l.calls(lengths, 6)
    return loops, texts, calls


def whole(loops, texts, calls, only=None):
    chosen = [l for l in loops if only is None or l.name in only]
    main = "\n".join([f"    let p{k} = place()" for k in range(max(3, *(len(l.slices) for l in chosen)))] + [calls[l.name] for l in chosen])
    return HEAD + "\n".join([filler(t) + folder(t) for t in INTS + FLOATS + ["bool"]] + [x.text() for x in RECORDS] + [texts[l.name] for l in chosen]) + "\nfn main(args: [str])\n    needs Out\n{\n    let every = args.len > 1\n" + main + "\n}\n"


def configurations(r):
    every = os.environ.get("LOOPS_ON")
    if every:
        return [tuple(w.split(":")) for w in every.split(",")]
    x86 = [("x86_64-linux", c) for c in WIDE + NATIVE]
    chosen = r.sample(x86, min(3, len(x86))) if x86 else []
    if r.random() < 0.15 and chosen:
        chosen[0] = (*chosen[0], "--small")
    if QEMU:
        chosen.append(("aarch64-linux", r.choice(ARM)))
    if NODE and r.random() < 0.5:
        chosen.append(("wasm32-wasi", r.choice(WASM)))
    return chosen


def built(source, out, flags, env=None):
    return subprocess.run([DREAM, "build", "-j", "1", "--no-cache", "--accept-assume", *flags, "-o", out, source], capture_output=True, text=True, timeout=300, env={**os.environ, **(env or {})})


def ran(target, out, args=()):
    command = [out]
    if target.startswith("aarch64"):
        command = [QEMU, out]
    if target.startswith("wasm"):
        command = [NODE, "--no-warnings", str(pathlib.Path(__file__).resolve().with_name("wasi.mjs")), out]
    try:
        x = subprocess.run([*command, *args], capture_output=True, text=True, timeout=120)
    except subprocess.TimeoutExpired:
        return "it did not end", None
    said = x.stderr.split("\n")[0][:200] if x.returncode else ""
    return x.stdout, "panic" if "panic" in x.stderr else x.returncode and f"left with {x.returncode} {said}"


def difference(want, got):
    if want == got:
        return None
    a, b = want[0].split("\n"), got[0].split("\n")
    for x, y in zip(a, b):
        if x != y:
            return x.split(" ")[0], f"{x} | {y}, {want[1]} | {got[1]}"
    longer = a if len(a) > len(b) else b
    return (longer[min(len(a), len(b)) - 1] or "end").split(" ")[0], f"{want[1]} | {got[1]} after {min(len(a), len(b))} lines"


def one(seed):
    r = random.Random(seed ^ 0x5EED)
    folder = pathlib.Path(tempfile.mkdtemp(prefix=f"loops-{seed}-", dir=os.environ.get("LOOPS_TEMP")))
    try:
        loops, texts, calls = program(seed)
        source = folder / "main.dream"
        left = {l.name for l in loops}
        while True:
            source.write_text(whole(loops, texts, calls, left))
            b = built(str(source), str(folder / "plain"), [])
            if b.returncode == 0:
                break
            bad = guilty(source, b.stderr + b.stdout)
            if not bad & left:
                return seed, "not built", b.stderr[:1500], 0, collections.Counter()
            if os.environ.get("LOOPS_SHOW"):
                print(b.stderr[:1500])
            left -= bad
        want = ran("", str(folder / "plain"))
        stops = []
        while want[1] and len(left) > 1:
            done = [w.split(" ")[0] for w in want[0].split("\n")]
            stopped = next(l.name for l in loops if l.name in left and l.name not in done)
            stops.append(stopped)
            left.discard(stopped)
            source.write_text(whole(loops, texts, calls, left))
            built(str(source), str(folder / "plain"), [])
            want = ran("", str(folder / "plain"))
        kinds = collections.Counter(k for l in loops if l.name in left for k in l.kinds + [l.shape])
        kinds["raw"] = sum(isinstance(l, Raw) for l in loops if l.name in left)
        kinds["stops"] = len(stops)
        if stops:
            alone = folder / "stops.dream"
            alone.write_text(whole(loops, texts, calls, {r.choice(stops)}))
            built(str(alone), str(folder / "stops"), [])
            wanted = ran("", str(folder / "stops"), ["each"])
            for target, cpu, *more in configurations(r)[-3:]:
                b = built(str(alone), str(folder / "fast"), ["-O", f"--target={target}", f"--cpu={cpu}", *more])
                d = ("compiler", b.stderr[-1500:]) if b.returncode else difference(wanted, ran(target, str(folder / "fast"), ["each"]))
                if d:
                    return keep(seed, alone, f"stops: {target} {cpu} {more}", d, len(left), kinds)
        if r.random() < 0.03:
            i = subprocess.run([DREAM, "run", "-j", "1", "--no-cache", "--accept-assume", "--interp", str(source)], capture_output=True, text=True)
            if (i.stdout, "panic" if "panic" in i.stderr else i.returncode and "left") != want:
                return keep(seed, source, "the interpreter", difference(want, (i.stdout, i.stderr[-300:])), len(left), kinds)
        for target, cpu, *more in configurations(r):
            env = {"DREAM_VEC_ANY": "1"} if r.random() < 0.3 else {}
            b = built(str(source), str(folder / "fast"), ["-O", f"--target={target}", f"--cpu={cpu}", *more], env)
            if b.returncode:
                return keep(seed, source, f"{target} {cpu} {more} {env}", ("compiler", b.stderr[-1500:]), len(left), kinds)
            d = difference(want, ran(target, str(folder / "fast")))
            if d:
                return keep(seed, source, f"{target} {cpu} {more} {env}", d, len(left), kinds)
        return seed, None, None, len(left), kinds
    except subprocess.TimeoutExpired as e:
        return keep(seed, folder / "main.dream", "a compiler that does not end", ("compiler", str(e)), 0, collections.Counter())
    finally:
        shutil.rmtree(folder, ignore_errors=True)


def guilty(source, said):
    lines = source.read_text().split("\n")
    bad = set()
    for part in said.replace(")", " ").replace("(", " ").split():
        words = part.split(":")
        if len(words) > 1 and words[0].endswith("main.dream") and words[1].isdigit():
            at = min(int(words[1]), len(lines)) - 1
            while at >= 0 and not lines[at].startswith("fn ") and not lines[at].startswith("    var h_f"):
                at -= 1
            w = lines[at].strip()
            bad.add(w.split("(")[0][3:] if w.startswith("fn ") else w.split(" ")[1][2:])
    return bad


def keep(seed, source, where, what, count, kinds):
    KEEP.mkdir(parents=True, exist_ok=True)
    shutil.copy(source, KEEP / f"{seed}.dream")
    return seed, where, what, count, kinds


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: loops.py FIRST_SEED COUNT [JOBS] [SECONDS]")
    first, count = int(sys.argv[1]), int(sys.argv[2])
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    until = time.time() + (int(sys.argv[4]) if len(sys.argv) > 4 else 1 << 30)
    programs = functions = failed = 0
    kinds = collections.Counter()
    told = time.time()
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        waiting, seeds = set(), iter(range(first, first + count))
        while True:
            while len(waiting) < jobs * 2 and time.time() < until and failed < 200:
                seed = next(seeds, None)
                if seed is None:
                    break
                waiting.add(pool.submit(one, seed))
            if not waiting:
                break
            done, waiting = concurrent.futures.wait(waiting, return_when=concurrent.futures.FIRST_COMPLETED)
            for d in done:
                seed, where, what, n, k = d.result()
                programs, functions = programs + 1, functions + n
                kinds.update(k)
                if time.time() > told + 60:
                    told = time.time()
                    print(f"{programs} programs, {functions} loops, {failed} failures", flush=True)
                if where:
                    failed += 1
                    print(f"seed {seed}: {where}: {what}", flush=True)
    print(f"{programs} programs, {functions} loops, {failed} failures")
    print(", ".join(f"{k} {n}" for k, n in kinds.most_common()))
    if failed:
        print(f"kept in {KEEP}")
    sys.exit(bool(failed))


if __name__ == "__main__":
    main()
