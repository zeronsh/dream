import random
import sys
from pathlib import Path

KINDS = {}


def kind(f):
    KINDS[f.__name__] = f
    return f


@kind
def kernels(i, r):
    a, b, c = r.randrange(3, 99), r.randrange(1, 9), r.choice([16, 32, 64])
    dream = f"""
fn fill_{i}(mut xs: [u32], seed: u32) {{
    var x = seed
    for mut v in mut xs {{
        x = x *% 1664525 +% {a}
        v = x >> 16
    }}
}}

fn sum_{i}(xs: [u32]) -> u64 {{
    var total = 0u64
    for v in xs {{ total += v as u64 }}
    total
}}

fn mix_{i}(xs: [u32], ys: [u32]) -> u32 {{
    var total = {b}u32
    for i in 0..xs.len {{
        if i < ys.len {{ total = (total ^ xs[i]) +% ys[i] *% {a} }}
    }}
    total
}}

fn sort_{i}(mut xs: [u32]) {{
    for i in 1..xs.len {{
        let v = xs[i]
        var j = i
        while j > 0 && xs[j - 1] > v {{
            xs[j] = xs[j - 1]
            j -= 1
        }}
        xs[j] = v
    }}
}}

fn unit_{i}(seed: u32) -> u32 {{
    var xs = [0u32; {c}]
    var ys = [0u32; {c}]
    fill_{i}(mut xs, seed)
    fill_{i}(mut ys, seed ^ {a})
    let before = mix_{i}(xs, ys)
    sort_{i}(mut xs)
    before +% mix_{i}(xs, ys) +% (sum_{i}(ys) as u32) +% xs[{c // 2}]
}}
"""
    cc = f"""
static void fill_{i}(uint32_t *xs, size_t n, uint32_t seed) {{
    uint32_t x = seed;
    for (size_t i = 0; i < n; i++) {{
        x = x * 1664525u + {a}u;
        xs[i] = x >> 16;
    }}
}}

static uint64_t sum_{i}(const uint32_t *xs, size_t n) {{
    uint64_t total = 0;
    for (size_t i = 0; i < n; i++) total += xs[i];
    return total;
}}

static uint32_t mix_{i}(const uint32_t *xs, size_t n, const uint32_t *ys, size_t m) {{
    uint32_t total = {b}u;
    for (size_t i = 0; i < n; i++) {{
        if (i < m) total = (total ^ xs[i]) + ys[i] * {a}u;
    }}
    return total;
}}

static void sort_{i}(uint32_t *xs, size_t n) {{
    for (size_t i = 1; i < n; i++) {{
        uint32_t v = xs[i];
        size_t j = i;
        while (j > 0 && xs[j - 1] > v) {{
            xs[j] = xs[j - 1];
            j -= 1;
        }}
        xs[j] = v;
    }}
}}

static uint32_t unit_{i}(uint32_t seed) {{
    uint32_t xs[{c}], ys[{c}];
    fill_{i}(xs, {c}, seed);
    fill_{i}(ys, {c}, seed ^ {a}u);
    uint32_t before = mix_{i}(xs, {c}, ys, {c});
    sort_{i}(xs, {c});
    return before + mix_{i}(xs, {c}, ys, {c}) + (uint32_t)sum_{i}(ys, {c}) + xs[{c // 2}];
}}
"""
    rust = f"""
fn fill_{i}(xs: &mut [u32], seed: u32) {{
    let mut x = seed;
    for v in xs.iter_mut() {{
        x = x.wrapping_mul(1664525).wrapping_add({a});
        *v = x >> 16;
    }}
}}

fn sum_{i}(xs: &[u32]) -> u64 {{
    let mut total = 0u64;
    for v in xs {{
        total += *v as u64;
    }}
    total
}}

fn mix_{i}(xs: &[u32], ys: &[u32]) -> u32 {{
    let mut total = {b}u32;
    for i in 0..xs.len() {{
        if i < ys.len() {{
            total = (total ^ xs[i]).wrapping_add(ys[i].wrapping_mul({a}));
        }}
    }}
    total
}}

fn sort_{i}(xs: &mut [u32]) {{
    for i in 1..xs.len() {{
        let v = xs[i];
        let mut j = i;
        while j > 0 && xs[j - 1] > v {{
            xs[j] = xs[j - 1];
            j -= 1;
        }}
        xs[j] = v;
    }}
}}

pub fn unit_{i}(seed: u32) -> u32 {{
    let mut xs = [0u32; {c}];
    let mut ys = [0u32; {c}];
    fill_{i}(&mut xs, seed);
    fill_{i}(&mut ys, seed ^ {a});
    let before = mix_{i}(&xs, &ys);
    sort_{i}(&mut xs);
    before.wrapping_add(mix_{i}(&xs, &ys)).wrapping_add(sum_{i}(&ys) as u32).wrapping_add(xs[{c // 2}])
}}
"""
    go = f"""
func fill_{i}(xs []uint32, seed uint32) {{
	x := seed
	for i := range xs {{
		x = x*1664525 + {a}
		xs[i] = x >> 16
	}}
}}

func sum_{i}(xs []uint32) uint64 {{
	total := uint64(0)
	for _, v := range xs {{
		total += uint64(v)
	}}
	return total
}}

func mix_{i}(xs, ys []uint32) uint32 {{
	total := uint32({b})
	for i := 0; i < len(xs); i++ {{
		if i < len(ys) {{
			total = (total ^ xs[i]) + ys[i]*{a}
		}}
	}}
	return total
}}

func sort_{i}(xs []uint32) {{
	for i := 1; i < len(xs); i++ {{
		v := xs[i]
		j := i
		for j > 0 && xs[j-1] > v {{
			xs[j] = xs[j-1]
			j -= 1
		}}
		xs[j] = v
	}}
}}

func unit_{i}(seed uint32) uint32 {{
	var xs, ys [{c}]uint32
	fill_{i}(xs[:], seed)
	fill_{i}(ys[:], seed^{a})
	before := mix_{i}(xs[:], ys[:])
	sort_{i}(xs[:])
	return before + mix_{i}(xs[:], ys[:]) + uint32(sum_{i}(ys[:])) + xs[{c // 2}]
}}
"""
    zig = f"""
fn fill_{i}(xs: []u32, seed: u32) void {{
    var x = seed;
    for (xs) |*v| {{
        x = x *% 1664525 +% {a};
        v.* = x >> 16;
    }}
}}

fn sum_{i}(xs: []const u32) u64 {{
    var total: u64 = 0;
    for (xs) |v| total += v;
    return total;
}}

fn mix_{i}(xs: []const u32, ys: []const u32) u32 {{
    var total: u32 = {b};
    for (0..xs.len) |i| {{
        if (i < ys.len) total = (total ^ xs[i]) +% ys[i] *% {a};
    }}
    return total;
}}

fn sort_{i}(xs: []u32) void {{
    for (1..xs.len) |i| {{
        const v = xs[i];
        var j = i;
        while (j > 0 and xs[j - 1] > v) {{
            xs[j] = xs[j - 1];
            j -= 1;
        }}
        xs[j] = v;
    }}
}}

fn unit_{i}(seed: u32) u32 {{
    var xs = [_]u32{{0}} ** {c};
    var ys = [_]u32{{0}} ** {c};
    fill_{i}(&xs, seed);
    fill_{i}(&ys, seed ^ {a});
    const before = mix_{i}(&xs, &ys);
    sort_{i}(&xs);
    return before +% mix_{i}(&xs, &ys) +% @as(u32, @truncate(sum_{i}(&ys))) +% xs[{c // 2}];
}}
"""
    return dream, cc, rust, go, zig


@kind
def shapes(i, r):
    a, b, c = r.randrange(3, 99), r.randrange(2, 9), r.randrange(5, 20)
    dream = f"""
enum Shape{i} {{
    Circle {{ r: u32 }}
    Rect {{ w: u32, h: u32 }}
    Line(u32)
    Empty
}}

struct Tally{i} {{
    count: u32 = 0
    area: u32 = 0
    widest: u32 = 0
}}

fn shape_{i}(n: u32) -> Shape{i} {{
    match n % 4 {{
        0 => Shape{i}.Circle {{ r: n % {a} }}
        1 => Shape{i}.Rect {{ w: n % {b} + 1, h: n % {c} + {b} }}
        2 => Shape{i}.Line(n % 100)
        _ => Shape{i}.Empty
    }}
}}

fn area_{i}(s: Shape{i}) -> u32 {{
    match s {{
        Circle {{ r }} => 3 * r * r
        Rect {{ w, h }} => w * h
        Line(n) => if n > {a} {{ 1 }} else {{ 0 }}
        Empty => 0
    }}
}}

fn width_{i}(s: Shape{i}) -> u32 {{
    match s {{
        Circle {{ r }} => 2 * r
        Rect {{ w, h }} => if w > h {{ w }} else {{ h }}
        Line(n) => n
        Empty => {b}
    }}
}}

fn add_{i}(mut t: Tally{i}, s: Shape{i}) {{
    let w = width_{i}(s)
    t.count += 1
    t.area += area_{i}(s)
    if w > t.widest {{ t.widest = w }}
}}

fn unit_{i}(seed: u32) -> u32 {{
    var t = Tally{i} {{}}
    var x = seed
    for _ in 0..{c}u32 {{
        x = x *% 69069 +% {a}
        add_{i}(mut t, shape_{i}(x >> 8))
    }}
    t.area +% t.count *% t.widest
}}
"""
    cc = f"""
typedef struct {{ enum {{ Circle{i}, Rect{i}, Line{i}, Empty{i} }} tag; union {{ uint32_t r; struct {{ uint32_t w, h; }}; }}; }} Shape{i};
typedef struct {{ uint32_t count, area, widest; }} Tally{i};

static Shape{i} shape_{i}(uint32_t n) {{
    Shape{i} s = {{0}};
    switch (n % 4) {{
        case 0: s.tag = Circle{i}; s.r = n % {a}; break;
        case 1: s.tag = Rect{i}; s.w = n % {b} + 1; s.h = n % {c} + {b}; break;
        case 2: s.tag = Line{i}; s.r = n % 100; break;
        default: s.tag = Empty{i}; break;
    }}
    return s;
}}

static uint32_t area_{i}(const Shape{i} *s) {{
    switch (s->tag) {{
        case Circle{i}: return 3 * s->r * s->r;
        case Rect{i}: return s->w * s->h;
        case Line{i}: return s->r > {a} ? 1 : 0;
        default: return 0;
    }}
}}

static uint32_t width_{i}(const Shape{i} *s) {{
    switch (s->tag) {{
        case Circle{i}: return 2 * s->r;
        case Rect{i}: return s->w > s->h ? s->w : s->h;
        case Line{i}: return s->r;
        default: return {b};
    }}
}}

static void add_{i}(Tally{i} *t, const Shape{i} *s) {{
    uint32_t w = width_{i}(s);
    t->count += 1;
    t->area += area_{i}(s);
    if (w > t->widest) t->widest = w;
}}

static uint32_t unit_{i}(uint32_t seed) {{
    Tally{i} t = {{0}};
    uint32_t x = seed;
    for (uint32_t k = 0; k < {c}; k++) {{
        x = x * 69069u + {a}u;
        Shape{i} s = shape_{i}(x >> 8);
        add_{i}(&t, &s);
    }}
    return t.area + t.count * t.widest;
}}
"""
    rust = f"""
enum Shape{i} {{
    Circle {{ r: u32 }},
    Rect {{ w: u32, h: u32 }},
    Line(u32),
    Empty,
}}

struct Tally{i} {{
    count: u32,
    area: u32,
    widest: u32,
}}

fn shape_{i}(n: u32) -> Shape{i} {{
    match n % 4 {{
        0 => Shape{i}::Circle {{ r: n % {a} }},
        1 => Shape{i}::Rect {{ w: n % {b} + 1, h: n % {c} + {b} }},
        2 => Shape{i}::Line(n % 100),
        _ => Shape{i}::Empty,
    }}
}}

fn area_{i}(s: &Shape{i}) -> u32 {{
    match s {{
        Shape{i}::Circle {{ r }} => 3 * r * r,
        Shape{i}::Rect {{ w, h }} => w * h,
        Shape{i}::Line(n) => if *n > {a} {{ 1 }} else {{ 0 }},
        Shape{i}::Empty => 0,
    }}
}}

fn width_{i}(s: &Shape{i}) -> u32 {{
    match s {{
        Shape{i}::Circle {{ r }} => 2 * r,
        Shape{i}::Rect {{ w, h }} => if w > h {{ *w }} else {{ *h }},
        Shape{i}::Line(n) => *n,
        Shape{i}::Empty => {b},
    }}
}}

fn add_{i}(t: &mut Tally{i}, s: &Shape{i}) {{
    let w = width_{i}(s);
    t.count += 1;
    t.area += area_{i}(s);
    if w > t.widest {{
        t.widest = w;
    }}
}}

pub fn unit_{i}(seed: u32) -> u32 {{
    let mut t = Tally{i} {{ count: 0, area: 0, widest: 0 }};
    let mut x = seed;
    for _ in 0..{c}u32 {{
        x = x.wrapping_mul(69069).wrapping_add({a});
        add_{i}(&mut t, &shape_{i}(x >> 8));
    }}
    t.area.wrapping_add(t.count.wrapping_mul(t.widest))
}}
"""
    go = f"""
const (
	Circle{i} = iota
	Rect{i}
	Line{i}
	Empty{i}
)

type Shape{i} struct {{
	tag  int
	r    uint32
	w, h uint32
}}

type Tally{i} struct {{
	count, area, widest uint32
}}

func shape_{i}(n uint32) Shape{i} {{
	switch n % 4 {{
	case 0:
		return Shape{i}{{tag: Circle{i}, r: n % {a}}}
	case 1:
		return Shape{i}{{tag: Rect{i}, w: n%{b} + 1, h: n%{c} + {b}}}
	case 2:
		return Shape{i}{{tag: Line{i}, r: n % 100}}
	default:
		return Shape{i}{{tag: Empty{i}}}
	}}
}}

func area_{i}(s *Shape{i}) uint32 {{
	switch s.tag {{
	case Circle{i}:
		return 3 * s.r * s.r
	case Rect{i}:
		return s.w * s.h
	case Line{i}:
		if s.r > {a} {{
			return 1
		}}
		return 0
	default:
		return 0
	}}
}}

func width_{i}(s *Shape{i}) uint32 {{
	switch s.tag {{
	case Circle{i}:
		return 2 * s.r
	case Rect{i}:
		if s.w > s.h {{
			return s.w
		}}
		return s.h
	case Line{i}:
		return s.r
	default:
		return {b}
	}}
}}

func add_{i}(t *Tally{i}, s *Shape{i}) {{
	w := width_{i}(s)
	t.count += 1
	t.area += area_{i}(s)
	if w > t.widest {{
		t.widest = w
	}}
}}

func unit_{i}(seed uint32) uint32 {{
	t := Tally{i}{{}}
	x := seed
	for k := 0; k < {c}; k++ {{
		x = x*69069 + {a}
		s := shape_{i}(x >> 8)
		add_{i}(&t, &s)
	}}
	return t.area + t.count*t.widest
}}
"""
    zig = f"""
const Shape{i} = union(enum) {{
    circle: u32,
    rect: struct {{ w: u32, h: u32 }},
    line: u32,
    empty,
}};

const Tally{i} = struct {{
    count: u32 = 0,
    area: u32 = 0,
    widest: u32 = 0,
}};

fn shape_{i}(n: u32) Shape{i} {{
    return switch (n % 4) {{
        0 => .{{ .circle = n % {a} }},
        1 => .{{ .rect = .{{ .w = n % {b} + 1, .h = n % {c} + {b} }} }},
        2 => .{{ .line = n % 100 }},
        else => .empty,
    }};
}}

fn area_{i}(s: Shape{i}) u32 {{
    return switch (s) {{
        .circle => |r| 3 * r * r,
        .rect => |r| r.w * r.h,
        .line => |n| if (n > {a}) 1 else 0,
        .empty => 0,
    }};
}}

fn width_{i}(s: Shape{i}) u32 {{
    return switch (s) {{
        .circle => |r| 2 * r,
        .rect => |r| if (r.w > r.h) r.w else r.h,
        .line => |n| n,
        .empty => {b},
    }};
}}

fn add_{i}(t: *Tally{i}, s: Shape{i}) void {{
    const w = width_{i}(s);
    t.count += 1;
    t.area += area_{i}(s);
    if (w > t.widest) t.widest = w;
}}

fn unit_{i}(seed: u32) u32 {{
    var t = Tally{i}{{}};
    var x = seed;
    for (0..{c}) |_| {{
        x = x *% 69069 +% {a};
        add_{i}(&t, shape_{i}(x >> 8));
    }}
    return t.area +% t.count *% t.widest;
}}
"""
    return dream, cc, rust, go, zig


@kind
def lexer(i, r):
    a, b = r.randrange(3, 99), r.randrange(2, 9)
    words = " ".join(r.choice(["let", "x", "42", "foo_bar", "+", "(", ")", "1234", "while", "==", "y1", "{", "}"]) for _ in range(12)).replace("{", "<").replace("}", ">")
    dream = f"""
struct Lexer{i} {{
    pos: usize = 0
    line: u32 = 1
}}

fn is_word_{i}(c: u8) -> bool {{
    c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c == b'_'
}}

fn is_digit_{i}(c: u8) -> bool {{ c >= b'0' && c <= b'9' }}

fn next_{i}(mut lx: Lexer{i}, src: [u8]) -> u32 {{
    while lx.pos < src.len && src[lx.pos] == b' ' {{ lx.pos += 1 }}
    if lx.pos >= src.len {{ return 0 }}
    let first = src[lx.pos]
    lx.pos += 1
    if is_word_{i}(first) {{
        var hash = first as u32
        while lx.pos < src.len && (is_word_{i}(src[lx.pos]) || is_digit_{i}(src[lx.pos])) {{
            hash = hash *% 31 +% src[lx.pos] as u32
            lx.pos += 1
        }}
        return hash | 1
    }}
    if is_digit_{i}(first) {{
        var value = (first - b'0') as u32
        while lx.pos < src.len && is_digit_{i}(src[lx.pos]) {{
            value = value *% 10 +% (src[lx.pos] - b'0') as u32
            lx.pos += 1
        }}
        return value | 2
    }}
    match first {{
        b'(' => {a}
        b')' => {a + 1}
        b'+' => {a + 2}
        b'=' => {{
            if lx.pos < src.len && src[lx.pos] == b'=' {{
                lx.pos += 1
                return {a + 5}
            }}
            {a + 4}
        }}
        b'<' => {a + 7}
        b'>' => {a + 9}
        _ => {a + 11}
    }}
}}

fn unit_{i}(seed: u32) -> u32 {{
    let src = b"{words}"
    var lx = Lexer{i} {{}}
    var total = seed
    loop {{
        let t = next_{i}(mut lx, src)
        if t == 0 {{ break }}
        total = total *% {b} +% t
    }}
    total +% lx.line
}}
"""
    cc = f"""
typedef struct {{ size_t pos; uint32_t line; }} Lexer{i};

static bool is_word_{i}(uint8_t c) {{
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}}

static bool is_digit_{i}(uint8_t c) {{ return c >= '0' && c <= '9'; }}

static uint32_t next_{i}(Lexer{i} *lx, const uint8_t *src, size_t len) {{
    while (lx->pos < len && src[lx->pos] == ' ') lx->pos += 1;
    if (lx->pos >= len) return 0;
    uint8_t first = src[lx->pos];
    lx->pos += 1;
    if (is_word_{i}(first)) {{
        uint32_t hash = first;
        while (lx->pos < len && (is_word_{i}(src[lx->pos]) || is_digit_{i}(src[lx->pos]))) {{
            hash = hash * 31 + src[lx->pos];
            lx->pos += 1;
        }}
        return hash | 1;
    }}
    if (is_digit_{i}(first)) {{
        uint32_t value = first - '0';
        while (lx->pos < len && is_digit_{i}(src[lx->pos])) {{
            value = value * 10 + (uint32_t)(src[lx->pos] - '0');
            lx->pos += 1;
        }}
        return value | 2;
    }}
    switch (first) {{
        case '(': return {a};
        case ')': return {a + 1};
        case '+': return {a + 2};
        case '=':
            if (lx->pos < len && src[lx->pos] == '=') {{
                lx->pos += 1;
                return {a + 5};
            }}
            return {a + 4};
        case '<': return {a + 7};
        case '>': return {a + 9};
        default: return {a + 11};
    }}
}}

static uint32_t unit_{i}(uint32_t seed) {{
    static const char text[] = "{words}";
    Lexer{i} lx = {{0, 1}};
    uint32_t total = seed;
    for (;;) {{
        uint32_t t = next_{i}(&lx, (const uint8_t *)text, sizeof text - 1);
        if (t == 0) break;
        total = total * {b} + t;
    }}
    return total + lx.line;
}}
"""
    rust = f"""
struct Lexer{i} {{
    pos: usize,
    line: u32,
}}

fn is_word_{i}(c: u8) -> bool {{
    c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c == b'_'
}}

fn is_digit_{i}(c: u8) -> bool {{
    c >= b'0' && c <= b'9'
}}

fn next_{i}(lx: &mut Lexer{i}, src: &[u8]) -> u32 {{
    while lx.pos < src.len() && src[lx.pos] == b' ' {{
        lx.pos += 1;
    }}
    if lx.pos >= src.len() {{
        return 0;
    }}
    let first = src[lx.pos];
    lx.pos += 1;
    if is_word_{i}(first) {{
        let mut hash = first as u32;
        while lx.pos < src.len() && (is_word_{i}(src[lx.pos]) || is_digit_{i}(src[lx.pos])) {{
            hash = hash.wrapping_mul(31).wrapping_add(src[lx.pos] as u32);
            lx.pos += 1;
        }}
        return hash | 1;
    }}
    if is_digit_{i}(first) {{
        let mut value = (first - b'0') as u32;
        while lx.pos < src.len() && is_digit_{i}(src[lx.pos]) {{
            value = value.wrapping_mul(10).wrapping_add((src[lx.pos] - b'0') as u32);
            lx.pos += 1;
        }}
        return value | 2;
    }}
    match first {{
        b'(' => {a},
        b')' => {a + 1},
        b'+' => {a + 2},
        b'=' => {{
            if lx.pos < src.len() && src[lx.pos] == b'=' {{
                lx.pos += 1;
                return {a + 5};
            }}
            {a + 4}
        }}
        b'<' => {a + 7},
        b'>' => {a + 9},
        _ => {a + 11},
    }}
}}

pub fn unit_{i}(seed: u32) -> u32 {{
    let src = b"{words}";
    let mut lx = Lexer{i} {{ pos: 0, line: 1 }};
    let mut total = seed;
    loop {{
        let t = next_{i}(&mut lx, src);
        if t == 0 {{
            break;
        }}
        total = total.wrapping_mul({b}).wrapping_add(t);
    }}
    total.wrapping_add(lx.line)
}}
"""
    go = f"""
type Lexer{i} struct {{
	pos  int
	line uint32
}}

func is_word_{i}(c byte) bool {{
	return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c == '_'
}}

func is_digit_{i}(c byte) bool {{
	return c >= '0' && c <= '9'
}}

func next_{i}(lx *Lexer{i}, src []byte) uint32 {{
	for lx.pos < len(src) && src[lx.pos] == ' ' {{
		lx.pos += 1
	}}
	if lx.pos >= len(src) {{
		return 0
	}}
	first := src[lx.pos]
	lx.pos += 1
	if is_word_{i}(first) {{
		hash := uint32(first)
		for lx.pos < len(src) && (is_word_{i}(src[lx.pos]) || is_digit_{i}(src[lx.pos])) {{
			hash = hash*31 + uint32(src[lx.pos])
			lx.pos += 1
		}}
		return hash | 1
	}}
	if is_digit_{i}(first) {{
		value := uint32(first - '0')
		for lx.pos < len(src) && is_digit_{i}(src[lx.pos]) {{
			value = value*10 + uint32(src[lx.pos]-'0')
			lx.pos += 1
		}}
		return value | 2
	}}
	switch first {{
	case '(':
		return {a}
	case ')':
		return {a + 1}
	case '+':
		return {a + 2}
	case '=':
		if lx.pos < len(src) && src[lx.pos] == '=' {{
			lx.pos += 1
			return {a + 5}
		}}
		return {a + 4}
	case '<':
		return {a + 7}
	case '>':
		return {a + 9}
	default:
		return {a + 11}
	}}
}}

func unit_{i}(seed uint32) uint32 {{
	src := []byte("{words}")
	lx := Lexer{i}{{line: 1}}
	total := seed
	for {{
		t := next_{i}(&lx, src)
		if t == 0 {{
			break
		}}
		total = total*{b} + t
	}}
	return total + lx.line
}}
"""
    return dream, cc, rust, go


@kind
def matrices(i, r):
    a, b, n = r.randrange(3, 99), r.randrange(2, 9), r.choice([3, 4, 5])
    dream = f"""
struct Matrix{i} {{
    cells: [f64; {n * n}]
}}

fn matrix_{i}(seed: u32) -> Matrix{i} {{
    var m = Matrix{i} {{ cells: [0.0; {n * n}] }}
    for i in 0..{n * n}usize {{ m.cells[i] = ((seed >> (i as u32 & 7)) & {a}) as f64 }}
    m
}}

fn product_{i}(a: Matrix{i}, b: Matrix{i}) -> Matrix{i} {{
    var c = Matrix{i} {{ cells: [0.0; {n * n}] }}
    for i in 0..{n}usize {{
        for j in 0..{n}usize {{
            var total = 0.0
            for k in 0..{n}usize {{ total += a.cells[i * {n} + k] * b.cells[k * {n} + j] }}
            c.cells[i * {n} + j] = total
        }}
    }}
    c
}}

fn trace_{i}(m: Matrix{i}) -> f64 {{
    var total = 0.0
    for i in 0..{n}usize {{ total += m.cells[i * {n + 1}] }}
    total
}}

fn unit_{i}(seed: u32) -> u32 {{
    let a = matrix_{i}(seed)
    let b = matrix_{i}(seed ^ {a * 77})
    let c = product_{i}(product_{i}(a, b), a)
    var t = trace_{i}(c)
    while t > 100000.0 {{ t = t / {b}.0 }}
    t as u32
}}
"""
    cc = f"""
typedef struct {{ double cells[{n * n}]; }} Matrix{i};

static Matrix{i} matrix_{i}(uint32_t seed) {{
    Matrix{i} m = {{0}};
    for (size_t i = 0; i < {n * n}; i++) m.cells[i] = (double)((seed >> ((uint32_t)i & 7)) & {a});
    return m;
}}

static Matrix{i} product_{i}(const Matrix{i} *a, const Matrix{i} *b) {{
    Matrix{i} c = {{0}};
    for (size_t i = 0; i < {n}; i++) {{
        for (size_t j = 0; j < {n}; j++) {{
            double total = 0;
            for (size_t k = 0; k < {n}; k++) total += a->cells[i * {n} + k] * b->cells[k * {n} + j];
            c.cells[i * {n} + j] = total;
        }}
    }}
    return c;
}}

static double trace_{i}(const Matrix{i} *m) {{
    double total = 0;
    for (size_t i = 0; i < {n}; i++) total += m->cells[i * {n + 1}];
    return total;
}}

static uint32_t unit_{i}(uint32_t seed) {{
    Matrix{i} a = matrix_{i}(seed), b = matrix_{i}(seed ^ {a * 77}u);
    Matrix{i} ab = product_{i}(&a, &b);
    Matrix{i} c = product_{i}(&ab, &a);
    double t = trace_{i}(&c);
    while (t > 100000.0) t = t / {b}.0;
    return (uint32_t)t;
}}
"""
    rust = f"""
struct Matrix{i} {{
    cells: [f64; {n * n}],
}}

fn matrix_{i}(seed: u32) -> Matrix{i} {{
    let mut m = Matrix{i} {{ cells: [0.0; {n * n}] }};
    for i in 0..{n * n}usize {{
        m.cells[i] = ((seed >> (i as u32 & 7)) & {a}) as f64;
    }}
    m
}}

fn product_{i}(a: &Matrix{i}, b: &Matrix{i}) -> Matrix{i} {{
    let mut c = Matrix{i} {{ cells: [0.0; {n * n}] }};
    for i in 0..{n}usize {{
        for j in 0..{n}usize {{
            let mut total = 0.0;
            for k in 0..{n}usize {{
                total += a.cells[i * {n} + k] * b.cells[k * {n} + j];
            }}
            c.cells[i * {n} + j] = total;
        }}
    }}
    c
}}

fn trace_{i}(m: &Matrix{i}) -> f64 {{
    let mut total = 0.0;
    for i in 0..{n}usize {{
        total += m.cells[i * {n + 1}];
    }}
    total
}}

pub fn unit_{i}(seed: u32) -> u32 {{
    let a = matrix_{i}(seed);
    let b = matrix_{i}(seed ^ {a * 77});
    let c = product_{i}(&product_{i}(&a, &b), &a);
    let mut t = trace_{i}(&c);
    while t > 100000.0 {{
        t = t / {b}.0;
    }}
    t as u32
}}
"""
    go = f"""
type Matrix{i} struct {{
	cells [{n * n}]float64
}}

func matrix_{i}(seed uint32) Matrix{i} {{
	m := Matrix{i}{{}}
	for i := 0; i < {n * n}; i++ {{
		m.cells[i] = float64((seed >> (uint32(i) & 7)) & {a})
	}}
	return m
}}

func product_{i}(a, b *Matrix{i}) Matrix{i} {{
	c := Matrix{i}{{}}
	for i := 0; i < {n}; i++ {{
		for j := 0; j < {n}; j++ {{
			total := 0.0
			for k := 0; k < {n}; k++ {{
				total += a.cells[i*{n}+k] * b.cells[k*{n}+j]
			}}
			c.cells[i*{n}+j] = total
		}}
	}}
	return c
}}

func trace_{i}(m *Matrix{i}) float64 {{
	total := 0.0
	for i := 0; i < {n}; i++ {{
		total += m.cells[i*{n + 1}]
	}}
	return total
}}

func unit_{i}(seed uint32) uint32 {{
	a := matrix_{i}(seed)
	b := matrix_{i}(seed ^ {a * 77})
	ab := product_{i}(&a, &b)
	c := product_{i}(&ab, &a)
	t := trace_{i}(&c)
	for t > 100000.0 {{
		t = t / {b}.0
	}}
	return uint32(t)
}}
"""
    return dream, cc, rust, go


@kind
def machine(i, r):
    a, b, c = r.randrange(3, 99), r.randrange(2, 9), r.randrange(20, 60)
    ops = [r.randrange(0, 8) for _ in range(16)]
    program = ", ".join(map(str, ops))
    dream = f"""
struct Machine{i} {{
    stack: [u32; 16]
    top: usize
    steps: u32
}}

fn push_{i}(mut m: Machine{i}, v: u32) {{
    if m.top < 16 {{
        m.stack[m.top] = v
        m.top += 1
    }}
}}

fn pop_{i}(mut m: Machine{i}) -> u32 {{
    if m.top == 0 {{ return {b} }}
    m.top -= 1
    m.stack[m.top]
}}

fn step_{i}(mut m: Machine{i}, op: u8, arg: u32) {{
    m.steps += 1
    match op {{
        0 => push_{i}(mut m, arg)
        1 => {{
            let (x, y) = (pop_{i}(mut m), pop_{i}(mut m))
            push_{i}(mut m, x +% y)
        }}
        2 => {{
            let (x, y) = (pop_{i}(mut m), pop_{i}(mut m))
            push_{i}(mut m, x *% y +% {a})
        }}
        3 => {{
            let x = pop_{i}(mut m)
            push_{i}(mut m, x)
            push_{i}(mut m, x ^ {a})
        }}
        4 => push_{i}(mut m, m.steps)
        5 => {{
            let x = pop_{i}(mut m)
            if x > {a} {{ push_{i}(mut m, x / {b}) }} else {{ push_{i}(mut m, x + 1) }}
        }}
        6 => {{
            let x = pop_{i}(mut m)
            push_{i}(mut m, x >> 3 | x << 29)
        }}
        _ => push_{i}(mut m, {c})
    }}
}}

fn unit_{i}(seed: u32) -> u32 {{
    let program: [u8; 16] = [{program}]
    var m = Machine{i} {{ stack: [0; 16], top: 0, steps: 0 }}
    for round in 0..{b}u32 {{
        for op in program {{ step_{i}(mut m, op, seed +% round) }}
    }}
    var total = m.steps
    while m.top > 0 {{ total = total *% 33 ^ pop_{i}(mut m) }}
    total
}}
"""
    cc = f"""
typedef struct {{ uint32_t stack[16]; size_t top; uint32_t steps; }} Machine{i};

static void push_{i}(Machine{i} *m, uint32_t v) {{
    if (m->top < 16) {{
        m->stack[m->top] = v;
        m->top += 1;
    }}
}}

static uint32_t pop_{i}(Machine{i} *m) {{
    if (m->top == 0) return {b};
    m->top -= 1;
    return m->stack[m->top];
}}

static void step_{i}(Machine{i} *m, uint8_t op, uint32_t arg) {{
    uint32_t x, y;
    m->steps += 1;
    switch (op) {{
        case 0: push_{i}(m, arg); break;
        case 1:
            x = pop_{i}(m);
            y = pop_{i}(m);
            push_{i}(m, x + y);
            break;
        case 2:
            x = pop_{i}(m);
            y = pop_{i}(m);
            push_{i}(m, x * y + {a}u);
            break;
        case 3:
            x = pop_{i}(m);
            push_{i}(m, x);
            push_{i}(m, x ^ {a}u);
            break;
        case 4: push_{i}(m, m->steps); break;
        case 5:
            x = pop_{i}(m);
            if (x > {a}) push_{i}(m, x / {b});
            else push_{i}(m, x + 1);
            break;
        case 6:
            x = pop_{i}(m);
            push_{i}(m, x >> 3 | x << 29);
            break;
        default: push_{i}(m, {c}); break;
    }}
}}

static uint32_t unit_{i}(uint32_t seed) {{
    static const uint8_t program[16] = {{{program}}};
    Machine{i} m = {{0}};
    for (uint32_t round = 0; round < {b}; round++) {{
        for (size_t k = 0; k < 16; k++) step_{i}(&m, program[k], seed + round);
    }}
    uint32_t total = m.steps;
    while (m.top > 0) total = (total * 33) ^ pop_{i}(&m);
    return total;
}}
"""
    rust = f"""
struct Machine{i} {{
    stack: [u32; 16],
    top: usize,
    steps: u32,
}}

fn push_{i}(m: &mut Machine{i}, v: u32) {{
    if m.top < 16 {{
        m.stack[m.top] = v;
        m.top += 1;
    }}
}}

fn pop_{i}(m: &mut Machine{i}) -> u32 {{
    if m.top == 0 {{
        return {b};
    }}
    m.top -= 1;
    m.stack[m.top]
}}

fn step_{i}(m: &mut Machine{i}, op: u8, arg: u32) {{
    m.steps += 1;
    match op {{
        0 => push_{i}(m, arg),
        1 => {{
            let (x, y) = (pop_{i}(m), pop_{i}(m));
            push_{i}(m, x.wrapping_add(y));
        }}
        2 => {{
            let (x, y) = (pop_{i}(m), pop_{i}(m));
            push_{i}(m, x.wrapping_mul(y).wrapping_add({a}));
        }}
        3 => {{
            let x = pop_{i}(m);
            push_{i}(m, x);
            push_{i}(m, x ^ {a});
        }}
        4 => push_{i}(m, m.steps),
        5 => {{
            let x = pop_{i}(m);
            if x > {a} {{ push_{i}(m, x / {b}) }} else {{ push_{i}(m, x + 1) }}
        }}
        6 => {{
            let x = pop_{i}(m);
            push_{i}(m, x >> 3 | x << 29);
        }}
        _ => push_{i}(m, {c}),
    }}
}}

pub fn unit_{i}(seed: u32) -> u32 {{
    let program: [u8; 16] = [{program}];
    let mut m = Machine{i} {{ stack: [0; 16], top: 0, steps: 0 }};
    for round in 0..{b}u32 {{
        for op in program {{
            step_{i}(&mut m, op, seed.wrapping_add(round));
        }}
    }}
    let mut total = m.steps;
    while m.top > 0 {{
        total = total.wrapping_mul(33) ^ pop_{i}(&mut m);
    }}
    total
}}
"""
    go = f"""
type Machine{i} struct {{
	stack [16]uint32
	top   int
	steps uint32
}}

func push_{i}(m *Machine{i}, v uint32) {{
	if m.top < 16 {{
		m.stack[m.top] = v
		m.top += 1
	}}
}}

func pop_{i}(m *Machine{i}) uint32 {{
	if m.top == 0 {{
		return {b}
	}}
	m.top -= 1
	return m.stack[m.top]
}}

func step_{i}(m *Machine{i}, op byte, arg uint32) {{
	m.steps += 1
	switch op {{
	case 0:
		push_{i}(m, arg)
	case 1:
		x, y := pop_{i}(m), pop_{i}(m)
		push_{i}(m, x+y)
	case 2:
		x, y := pop_{i}(m), pop_{i}(m)
		push_{i}(m, x*y+{a})
	case 3:
		x := pop_{i}(m)
		push_{i}(m, x)
		push_{i}(m, x^{a})
	case 4:
		push_{i}(m, m.steps)
	case 5:
		x := pop_{i}(m)
		if x > {a} {{
			push_{i}(m, x/{b})
		}} else {{
			push_{i}(m, x+1)
		}}
	case 6:
		x := pop_{i}(m)
		push_{i}(m, x>>3|x<<29)
	default:
		push_{i}(m, {c})
	}}
}}

func unit_{i}(seed uint32) uint32 {{
	program := [16]byte{{{program}}}
	m := Machine{i}{{}}
	for round := uint32(0); round < {b}; round++ {{
		for _, op := range program {{
			step_{i}(&m, op, seed+round)
		}}
	}}
	total := m.steps
	for m.top > 0 {{
		total = total*33 ^ pop_{i}(&m)
	}}
	return total
}}
"""
    return dream, cc, rust, go


UNITS_PER_GROUP = 16


def group(g, members, r):
    earlier = [r.randrange(0, g) for _ in range(2)] if g else []
    lines = [(f"unit_{u}", f"unit_{u}") for u in members]
    calls = [name for name, _ in lines]
    dream = f"\nfn group_{g}(seed: u32, depth: u32) -> u32 {{\n    var total = seed\n"
    cc = f"\nstatic uint32_t group_{g}(uint32_t seed, uint32_t depth) {{\n    uint32_t total = seed;\n"
    rust = f"\npub fn group_{g}(seed: u32, depth: u32) -> u32 {{\n    let mut total = seed;\n"
    go = f"\nfunc group_{g}(seed, depth uint32) uint32 {{\n\ttotal := seed\n"
    zig = f"\nfn group_{g}(seed: u32, depth: u32) u32 {{\n    var total = seed;\n" + ("" if earlier else "    _ = depth;\n")
    for name in calls:
        dream += f"    total = total *% 31 +% {name}(total)\n"
        cc += f"    total = total * 31 + {name}(total);\n"
        rust += f"    total = total.wrapping_mul(31).wrapping_add({name}(total));\n"
        go += f"\ttotal = total*31 + {name}(total)\n"
        zig += f"    total = total *% 31 +% {name}(total);\n"
    for e in earlier:
        dream += f"    if depth > 0 {{ total = total ^ group_{e}(total, depth - 1) }}\n"
        cc += f"    if (depth > 0) total = total ^ group_{e}(total, depth - 1);\n"
        rust += f"    if depth > 0 {{\n        total = total ^ group_{e}(total, depth - 1);\n    }}\n"
        go += f"\tif depth > 0 {{\n\t\ttotal = total ^ group_{e}(total, depth-1)\n\t}}\n"
        zig += f"    if (depth > 0) total = total ^ group_{e}(total, depth - 1);\n"
    return dream + "    total\n}\n", cc + "    return total;\n}\n", rust + "    total\n}\n", go + "\treturn total\n}\n", zig + "    return total;\n}\n"


def program(lines, seed, kinds=None):
    r = random.Random(seed)
    kinds = [KINDS[k] for k in kinds or KINDS]
    parts = [[], [], [], [], []]
    written, unit, groups = 0, 0, 0
    members = []

    def add(texts):
        for out, text in zip(parts, texts):
            out.append(text)
        return texts[0].count("\n")

    while written < lines or members:
        written += add(r.choice(kinds)(unit, r))
        members.append(unit)
        unit += 1
        if len(members) == UNITS_PER_GROUP or written >= lines:
            written += add(group(groups, members, r))
            groups += 1
            members = []
    calls = range(groups)
    dream = "".join(parts[0]) + "\nfn main()\n    needs Out\n{\n    var total = 1u32\n" + "".join(f"    total = total ^ group_{g}(total, 1)\n" for g in calls) + '    Out.println("{total}")\n}\n'
    cc = "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n#include <stdio.h>\n" + "".join(parts[1]) + "\nint main(void) {\n    uint32_t total = 1;\n" + "".join(f"    total = total ^ group_{g}(total, 1);\n" for g in calls) + '    printf("%u\\n", total);\n}\n'
    rust = "".join(parts[2]) + "\nfn main() {\n    let mut total = 1u32;\n" + "".join(f"    total = total ^ group_{g}(total, 1);\n" for g in calls) + '    println!("{total}");\n}\n'
    go = 'package main\n\nimport "fmt"\n' + "".join(parts[3]) + "\nfunc main() {\n\ttotal := uint32(1)\n" + "".join(f"\ttotal = total ^ group_{g}(total, 1)\n" for g in calls) + '\tfmt.Println(total)\n}\n'
    zig = 'const std = @import("std");\n' + "".join(parts[4]) + "\npub fn main() !void {\n    var total: u32 = 1;\n" + "".join(f"    total = total ^ group_{g}(total, 1);\n" for g in calls) + '    var text: [32]u8 = undefined;\n    try std.fs.File.stdout().writeAll(try std.fmt.bufPrint(&text, "{d}\\n", .{total}));\n}\n'
    return (dream, cc, rust, go, zig) if len(parts[4]) == len(parts[0]) else (dream, cc, rust, go)


def main():
    lines, out = int(sys.argv[1]), Path(sys.argv[2])
    out.parent.mkdir(parents=True, exist_ok=True)
    for text, extension in zip(program(lines, 1, sys.argv[3:]), ["dream", "c", "rs", "go", "zig"]):
        out.with_suffix("." + extension).write_text(text)


if __name__ == "__main__":
    main()
