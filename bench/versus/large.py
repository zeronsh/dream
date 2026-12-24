import pathlib, random, shutil, sys

from build import ROOT

sys.path.insert(0, str(ROOT / "bench/compile"))
import generate

UNITS = 16


def kernels(i, r):
    a, b, c = r.randrange(3, 99), r.randrange(1, 9), r.choice([16, 32, 64])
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
    var xs: [{c}]u32 = @splat(0);
    var ys: [{c}]u32 = @splat(0);
    fill_{i}(&xs, seed);
    fill_{i}(&ys, seed ^ {a});
    const before = mix_{i}(&xs, &ys);
    sort_{i}(&xs);
    return before +% mix_{i}(&xs, &ys) +% @as(u32, @truncate(sum_{i}(&ys))) +% xs[{c // 2}];
}}
"""
    odin = f"""
fill_{i} :: proc(xs: []u32, seed: u32) {{
	x := seed
	for &v in xs {{
		x = x * 1664525 + {a}
		v = x >> 16
	}}
}}

sum_{i} :: proc(xs: []u32) -> (total: u64) {{
	for v in xs do total += u64(v)
	return
}}

mix_{i} :: proc(xs, ys: []u32) -> u32 {{
	total: u32 = {b}
	for i in 0 ..< len(xs) {{
		if i < len(ys) do total = (total ~ xs[i]) + ys[i] * {a}
	}}
	return total
}}

sort_{i} :: proc(xs: []u32) {{
	for i in 1 ..< len(xs) {{
		v := xs[i]
		j := i
		for j > 0 && xs[j - 1] > v {{
			xs[j] = xs[j - 1]
			j -= 1
		}}
		xs[j] = v
	}}
}}

unit_{i} :: proc(seed: u32) -> u32 {{
	xs, ys: [{c}]u32
	fill_{i}(xs[:], seed)
	fill_{i}(ys[:], seed ~ {a})
	before := mix_{i}(xs[:], ys[:])
	sort_{i}(xs[:])
	return before + mix_{i}(xs[:], ys[:]) + u32(sum_{i}(ys[:])) + xs[{c // 2}]
}}
"""
    blood = f"""
@overflow(wrap)
fn fill_{i}(mut xs: [u32], seed: u32) {{
    let x = seed
    for i in 0..xs.len() {{
        x = x * 1664525 + {a}
        xs[i] = x >> 16
    }}
}}

fn sum_{i}(xs: [u32]) -> u64 {{
    let total: u64 = 0
    for v in xs {{ total += v.to_u64() }}
    total
}}

@overflow(wrap)
fn mix_{i}(xs: [u32], ys: [u32]) -> u32 {{
    let total: u32 = {b}
    for i in 0..xs.len() {{
        if i < ys.len() {{ total = (total ^ xs[i]) + ys[i] * {a} }}
    }}
    total
}}

fn sort_{i}(mut xs: [u32]) {{
    for i in 1..xs.len() {{
        let v = xs[i]
        let j = i
        while j > 0 && xs[j - 1] > v {{
            xs[j] = xs[j - 1]
            j -= 1
        }}
        xs[j] = v
    }}
}}

@overflow(wrap)
fn unit_{i}(seed: u32) -> u32 {{
    let xs: [u32; {c}] = [0; {c}]
    let ys: [u32; {c}] = [0; {c}]
    fill_{i}(mut xs, seed)
    fill_{i}(mut ys, seed ^ {a})
    let before = mix_{i}(xs, ys)
    sort_{i}(mut xs)
    before + mix_{i}(xs, ys) + (sum_{i}(ys) & 0xffffffff).to_u32() + xs[{c // 2}]
}}
"""
    return zig, odin, blood


def shapes(i, r):
    a, b, c = r.randrange(3, 99), r.randrange(2, 9), r.randrange(5, 20)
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
    var t: Tally{i} = .{{}};
    var x = seed;
    for (0..{c}) |_| {{
        x = x *% 69069 +% {a};
        add_{i}(&t, shape_{i}(x >> 8));
    }}
    return t.area +% t.count *% t.widest;
}}
"""
    odin = f"""
Circle{i} :: struct {{r: u32}}
Rect{i} :: struct {{w, h: u32}}
Line{i} :: distinct u32
Shape{i} :: union {{Circle{i}, Rect{i}, Line{i}}}

Tally{i} :: struct {{
	count, area, widest: u32,
}}

shape_{i} :: proc(n: u32) -> Shape{i} {{
	switch n % 4 {{
	case 0: return Circle{i}{{n % {a}}}
	case 1: return Rect{i}{{n % {b} + 1, n % {c} + {b}}}
	case 2: return Line{i}(n % 100)
	}}
	return nil
}}

area_{i} :: proc(s: Shape{i}) -> u32 {{
	switch v in s {{
	case Circle{i}: return 3 * v.r * v.r
	case Rect{i}: return v.w * v.h
	case Line{i}: return 1 if v > {a} else 0
	}}
	return 0
}}

width_{i} :: proc(s: Shape{i}) -> u32 {{
	switch v in s {{
	case Circle{i}: return 2 * v.r
	case Rect{i}: return v.w if v.w > v.h else v.h
	case Line{i}: return u32(v)
	}}
	return {b}
}}

add_{i} :: proc(t: ^Tally{i}, s: Shape{i}) {{
	w := width_{i}(s)
	t.count += 1
	t.area += area_{i}(s)
	if w > t.widest do t.widest = w
}}

unit_{i} :: proc(seed: u32) -> u32 {{
	t: Tally{i}
	x := seed
	for _ in 0 ..< {c} {{
		x = x * 69069 + {a}
		add_{i}(&t, shape_{i}(x >> 8))
	}}
	return t.area + t.count * t.widest
}}
"""
    blood = f"""
enum Shape{i} {{ Circle {{ r: u32 }}, Rect {{ w: u32, h: u32 }}, Line {{ n: u32 }}, Empty }}

struct Tally{i} {{ count: u32, area: u32, widest: u32 }}

fn shape_{i}(n: u32) -> Shape{i} {{
    match n % 4 {{
        0 => Shape{i}.Circle {{ r: n % {a} }},
        1 => Shape{i}.Rect {{ w: n % {b} + 1, h: n % {c} + {b} }},
        2 => Shape{i}.Line {{ n: n % 100 }},
        _ => Shape{i}.Empty,
    }}
}}

fn area_{i}(s: Shape{i}) -> u32 {{
    match s {{
        .Circle {{ r }} => 3 * r * r,
        .Rect {{ w, h }} => w * h,
        .Line {{ n }} => if n > {a} {{ 1 }} else {{ 0 }},
        .Empty => 0,
    }}
}}

fn width_{i}(s: Shape{i}) -> u32 {{
    match s {{
        .Circle {{ r }} => 2 * r,
        .Rect {{ w, h }} => if w > h {{ w }} else {{ h }},
        .Line {{ n }} => n,
        .Empty => {b},
    }}
}}

fn add_{i}(mut t: Tally{i}, s: Shape{i}) {{
    let w = width_{i}(s)
    t.count += 1
    t.area += area_{i}(s)
    if w > t.widest {{ t.widest = w }}
}}

@overflow(wrap)
fn unit_{i}(seed: u32) -> u32 {{
    let t = Tally{i} {{ count: 0, area: 0, widest: 0 }}
    let x = seed
    for _ in 0..{c}u32 {{
        x = x * 69069 + {a}
        add_{i}(mut t, shape_{i}(x >> 8))
    }}
    t.area + t.count * t.widest
}}
"""
    return zig, odin, blood


OTHERS = {"kernels": kernels, "shapes": shapes}
ORDER = ["dream", "c", "rust", "go", "zig", "odin", "blood"]
FUNCTION = {
    "dream": ("{public}fn {name}(seed: u32{depth}) -> u32 {{\n    var total = seed\n", "    total = total *% 31 +% {call}(total)\n", "    if depth > 0 {{ total = total ^ {call}(total, depth - 1) }}\n", "    total\n}}\n", ", depth: u32"),
    "c": ("{public}uint32_t {name}(uint32_t seed{depth}) {{\n    uint32_t total = seed;\n", "    total = total * 31 + {call}(total);\n", "    if (depth > 0) total = total ^ {call}(total, depth - 1);\n", "    return total;\n}}\n", ", uint32_t depth"),
    "rust": ("{public}fn {name}(seed: u32{depth}) -> u32 {{\n    let mut total = seed;\n", "    total = total.wrapping_mul(31).wrapping_add({call}(total));\n", "    if depth > 0 {{\n        total = total ^ {call}(total, depth - 1);\n    }}\n", "    total\n}}\n", ", depth: u32"),
    "zig": ("{public}fn {name}(seed: u32{depth}) u32 {{\n    var total = seed;\n", "    total = total *% 31 +% {call}(total);\n", "    if (depth > 0) total = total ^ {call}(total, depth - 1);\n", "    return total;\n}}\n", ", depth: u32"),
    "odin": ("{name} :: proc(seed: u32{depth}) -> u32 {{\n\ttotal := seed\n", "\ttotal = total * 31 + {call}(total)\n", "\tif depth > 0 do total = total ~ {call}(total, depth - 1)\n", "\treturn total\n}}\n", ", depth: u32"),
    "blood": ("@overflow(wrap)\n{public}fn {name}(seed: u32{depth}) -> u32 {{\n    let total = seed\n", "    total = total * 31 + {call}(total)\n", "    if depth > 0 {{ total = total ^ {call}(total, depth - 1) }}\n", "    total\n}}\n", ", depth: u32"),
}
EDITED = {
    "dream": "\nfn edited(seed: u32) -> u32 {{ seed ^ {n} }}\n", "c": "\nstatic uint32_t edited(uint32_t seed) {{ return seed ^ {n}; }}\n", "rust": "\nfn edited(seed: u32) -> u32 {{\n    seed ^ {n}\n}}\n",
    "zig": "\nfn edited(seed: u32) u32 {{\n    return seed ^ {n};\n}}\n", "odin": "\nedited_{g} :: proc(seed: u32) -> u32 {{ return seed ~ {n} }}\n", "blood": "\nfn edited_{g}(seed: u32) -> u32 {{ seed ^ {n} }}\n",
}
CALL = {"dream": "group_{e}", "c": "group_{e}", "rust": "crate::part{e}::group_{e}", "zig": 'group_{e}', "odin": "group_{e}", "blood": "group_{e}"}
HEAD = {
    "dream": lambda g, earlier: "".join(f"use part{e}.group_{e}\n" for e in earlier),
    "c": lambda g, earlier: '#include "all.h"\n',
    "rust": lambda g, earlier: "",
    "zig": lambda g, earlier: "".join(f'const group_{e} = @import("part{e}.zig").group_{e};\n' for e in earlier),
    "odin": lambda g, earlier: "package main\n",
    "blood": lambda g, earlier: "namespace app\n",
}
MAIN = {
    "dream": lambda n: "".join(f"use part{g}.group_{g}\n" for g in range(n)) + "\nfn main()\n    needs Out\n{\n    var total = 1u32\n" + "".join(f"    total = total ^ group_{g}(total, 1)\n" for g in range(n)) + '    Out.println("{total}")\n}\n',
    "c": lambda n: '#include <stdio.h>\n#include "all.h"\n\nint main(void) {\n    uint32_t total = 1;\n' + "".join(f"    total = total ^ group_{g}(total, 1);\n" for g in range(n)) + '    printf("%u\\n", total);\n}\n',
    "rust": lambda n: "".join(f"mod part{g};\n" for g in range(n)) + "\nfn main() {\n    let mut total = 1u32;\n" + "".join(f"    total = total ^ part{g}::group_{g}(total, 1);\n" for g in range(n)) + '    println!("{total}");\n}\n',
    "zig": lambda n: 'const std = @import("std");\n\npub fn main(init: std.process.Init) !void {\n    var total: u32 = 1;\n' + "".join(f'    total = total ^ @import("part{g}.zig").group_{g}(total, 1);\n' for g in range(n)) + '    var room: [16]u8 = undefined;\n    try std.Io.File.stdout().writeStreamingAll(init.io, try std.fmt.bufPrint(&room, "{d}\\n", .{total}));\n}\n',
    "odin": lambda n: 'package main\n\nimport "core:fmt"\n\nmain :: proc() {\n\ttotal: u32 = 1\n' + "".join(f"\ttotal = total ~ group_{g}(total, 1)\n" for g in range(n)) + "\tfmt.println(total)\n}\n",
    "blood": lambda n: "namespace app\n\npub fn main() -> u8 needs { std.sys.Stdio } {\n    let total: u32 = 1\n" + "".join(f"    total = total ^ group_{g}(total, 1)\n" for g in range(n)) + '    try { std.sys.Stdio.write_out("$total\\n")? } catch { std.sys.IoError { .. } => return 1 }\n    0\n}\n',
}
ENDING = {"dream": "dream", "c": "c", "rust": "rs", "zig": "zig", "odin": "odin", "blood": "blood"}
MAKEFILE = """OBJECTS = {objects}
main: $(OBJECTS)
	$(CC) $(FLAGS) -o $@ $(OBJECTS)
%.o: %.c all.h
	$(CC) $(FLAGS) -c -o $@ $<
check: {checks}
check-%: %.c all.h
	$(CC) -fsyntax-only $<
"""


def write(folder, groups, seed=7):
    r = random.Random(seed)
    parts, unit = [], 0
    for g in range(groups):
        texts = {w: "" for w in ENDING}
        for u in range(unit, unit + UNITS):
            name = r.choice(sorted(OTHERS))
            state = r.getstate()
            made = generate.KINDS[name](u, r)
            again = random.Random()
            again.setstate(state)
            for who, text in zip(ORDER, [*made[:4], *OTHERS[name](u, again)]):
                if who in texts:
                    texts[who] += text
        earlier = sorted({r.randrange(0, g) for _ in range(2)}) if g else []
        for who in texts:
            start, one, deep, end, depth = FUNCTION[who]
            public = "" if who == "c" else "pub "
            body = start.format(public=public, name=f"group_{g}", depth=depth) + "".join(one.format(call=f"unit_{u}") for u in range(unit, unit + UNITS))
            body += one.format(call=f"edited_{g}" if who in ("odin", "blood") else "edited")
            if who == "zig" and not earlier:
                body += "    _ = depth;\n"
            body += "".join(deep.format(call=CALL[who].format(e=e)) for e in earlier) + end.format()
            texts[who] = HEAD[who](g, earlier) + texts[who] + EDITED[who].format(g=g, n=1000) + "\n" + body
        parts.append(texts)
        unit += UNITS
    for who, ending in ENDING.items():
        to = pathlib.Path(folder) / who
        shutil.rmtree(to, ignore_errors=True)
        source = to / "src" if who == "rust" else to
        source.mkdir(parents=True)
        for g, texts in enumerate(parts):
            (source / f"part{g}.{ending}").write_text(texts[who])
        (source / f"main.{ending}").write_text(MAIN[who](groups))
    c = pathlib.Path(folder) / "c"
    (c / "all.h").write_text("#pragma once\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n" + "".join(f"uint32_t group_{g}(uint32_t seed, uint32_t depth);\n" for g in range(groups)))
    names = ["main", *(f"part{g}" for g in range(groups))]
    (c / "Makefile").write_text(MAKEFILE.format(objects=" ".join(f"{n}.o" for n in names), checks=" ".join(f"check-{n}" for n in names)))
    (pathlib.Path(folder) / "rust/Cargo.toml").write_text('[workspace]\n\n[package]\nname = "large"\nversion = "0.1.0"\nedition = "2024"\n')
    (pathlib.Path(folder) / "blood/package.blood").write_text('Package { name: "app", entry: "app.main" }\n')
    return sum(texts["dream"].count("\n") for texts in parts)
