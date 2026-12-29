const std = @import("std");
const Allocator = std.mem.Allocator;

const Dice = struct {
    state: u64,

    fn next(dice: *Dice) u64 {
        dice.state = dice.state *% 6364136223846793005 +% 1442695040888963407;
        return dice.state;
    }

    fn roll(dice: *Dice, sides: u64) u64 {
        return (dice.next() >> 33) % sides;
    }

    fn part(dice: *Dice, sides: u64) f32 {
        return @floatFromInt(dice.roll(sides));
    }
};

const Op = enum(u8) { movi, mov, jeqi, andi, jz, muli, addi, jmp, shri, jlt, xor, add, halt };
const Ins = packed struct(u32) { op: Op, a: u8, b: u8, c: i8 };

fn ins(op: Op, a: u8, b: u8, c: i8) Ins {
    return .{ .op = op, .a = a, .b = b, .c = c };
}

const code = [_]Ins{
    ins(.movi, 1, 1, 0), ins(.mov, 2, 1, 0),  ins(.jeqi, 2, 1, 9),  ins(.andi, 3, 2, 1),  ins(.jz, 3, 0, 3),  ins(.muli, 2, 2, 3),
    ins(.addi, 2, 2, 1), ins(.jmp, 0, 0, 1),  ins(.shri, 2, 2, 1),  ins(.addi, 4, 4, 1),  ins(.xor, 5, 5, 2), ins(.jmp, 0, 0, -10),
    ins(.addi, 1, 1, 1), ins(.add, 6, 6, 5),  ins(.jlt, 1, 0, -14), ins(.halt, 0, 0, 0),
};

noinline fn runCode(program: [*]const Ins, r: *[256]u64) u64 {
    var pc = program;
    var i = pc[0];
    pc += 1;
    dispatch: switch (i.op) {
        inline else => |op| {
            const low: u8 = @bitCast(i.c);
            const far: usize = @bitCast(@as(isize, i.c));
            switch (op) {
                .movi => r[i.a] = i.b,
                .mov => r[i.a] = r[i.b],
                .jeqi => if (r[i.a] == i.b) {
                    pc = @ptrFromInt(@intFromPtr(pc) +% far *% 4);
                },
                .andi => r[i.a] = r[i.b] & low,
                .jz => if (r[i.a] == 0) {
                    pc = @ptrFromInt(@intFromPtr(pc) +% far *% 4);
                },
                .muli => r[i.a] = r[i.b] *% low,
                .addi => r[i.a] = r[i.b] +% low,
                .jmp => pc = @ptrFromInt(@intFromPtr(pc) +% far *% 4),
                .shri => r[i.a] = r[i.b] >> @truncate(low),
                .jlt => if (r[i.a] < r[i.b]) {
                    pc = @ptrFromInt(@intFromPtr(pc) +% far *% 4);
                },
                .xor => r[i.a] = r[i.b] ^ r[low],
                .add => r[i.a] = r[i.b] +% r[low],
                .halt => return r[4] ^ r[6],
            }
            i = pc[0];
            pc += 1;
            continue :dispatch i.op;
        },
    }
}

fn interpreter() u64 {
    var r: [256]u64 = @splat(0);
    r[0] = 100000;
    return runCode(&code, &r);
}

const Action = struct {
    call: *const fn (a: u64, x: u64) u64,
    a: u64,

    fn plus(a: u64, x: u64) u64 {
        return x +% a;
    }
    fn flip(a: u64, x: u64) u64 {
        return x ^ a;
    }
    fn times(a: u64, x: u64) u64 {
        return x *% (a | 1);
    }
    fn turn(a: u64, x: u64) u64 {
        return std.math.rotl(u64, x -% a, 7);
    }
};

fn callbacks(gpa: Allocator) !u64 {
    const kinds = [_]*const fn (u64, u64) u64{ Action.plus, Action.flip, Action.times, Action.turn };
    var dice: Dice = .{ .state = 9 };
    const table = try gpa.alloc(Action, 64);
    for (table, 0..) |*t, i| t.* = .{ .call = kinds[i % 4], .a = dice.next() };
    var x: u64 = 1;
    for (0..20000000) |i| {
        const act = &table[x >> 58];
        x = act.call(act.a, x) +% i;
    }
    return x;
}

const Shape = union(enum) {
    circle: u32,
    square: u32,
    rect: struct { w: u32, h: u32 },
    triangle: struct { base: u32, height: u32 },

    fn area(s: Shape) u64 {
        return switch (s) {
            .circle => |r| 3 * @as(u64, r) * r,
            .square => |a| @as(u64, a) * a,
            .rect => |r| @as(u64, r.w) * r.h,
            .triangle => |t| @as(u64, t.base) * t.height / 2,
        };
    }
};

fn shapes(gpa: Allocator) !u64 {
    var dice: Dice = .{ .state = 4 };
    const all = try gpa.alloc(Shape, 1000000);
    for (all) |*s| {
        const kind = dice.roll(4);
        const w: u32 = @intCast(dice.roll(100) + 1);
        const h: u32 = @intCast(dice.roll(100) + 1);
        s.* = switch (kind) {
            0 => .{ .circle = w },
            1 => .{ .square = w },
            2 => .{ .rect = .{ .w = w, .h = h } },
            else => .{ .triangle = .{ .base = w, .height = h } },
        };
    }
    var total: u64 = 0;
    for (0..20) |round| for (all) |s| {
        total +%= s.area() ^ round;
    };
    return total;
}

const Node = struct { key: u64, value: u64, left: ?*Node = null, right: ?*Node = null };

fn tree(gpa: Allocator) !u64 {
    var pool: std.heap.ArenaAllocator = .init(gpa);
    defer pool.deinit();
    const nodes = pool.allocator();
    var dice: Dice = .{ .state = 11 };
    var root: ?*Node = try nodes.create(Node);
    root.?.* = .{ .key = 1 << 63, .value = 0 };
    for (0..300000) |i| {
        const key = dice.next();
        var at = &root;
        while (at.*) |n| {
            if (n.key == key) break;
            at = if (key < n.key) &n.left else &n.right;
        } else {
            const fresh = try nodes.create(Node);
            fresh.* = .{ .key = key, .value = i };
            at.* = fresh;
        }
    }
    dice.state = 11;
    var sum: u64 = 0;
    for (0..600000) |round| {
        const key = dice.next() ^ (round & 1);
        var at = root;
        while (at) |n| {
            if (n.key == key) {
                sum +%= n.value;
                break;
            }
            at = if (key < n.key) n.left else n.right;
        }
    }
    return sum;
}

const Expr = union(enum) {
    number: u64,
    pair: struct { kind: u8, left: *const Expr, right: *const Expr },

    fn grow(gpa: Allocator, dice: *Dice, depth: usize) !*const Expr {
        const bits = dice.next() >> 40;
        if (depth == 0) {
            const e = try gpa.create(Expr);
            e.* = .{ .number = bits };
            return e;
        }
        const left = try grow(gpa, dice, depth - 1);
        const right = try grow(gpa, dice, depth - 1);
        const e = try gpa.create(Expr);
        e.* = .{ .pair = .{ .kind = @intCast(1 + bits % 3), .left = left, .right = right } };
        return e;
    }

    fn eval(e: *const Expr) u64 {
        switch (e.*) {
            .number => |n| return n,
            .pair => |p| {
                const a = p.left.eval();
                const b = p.right.eval();
                return switch (p.kind) {
                    1 => a +% b,
                    2 => a *% b,
                    else => a ^ b,
                };
            },
        }
    }
};

fn arena(gpa: Allocator) !u64 {
    var room: std.heap.ArenaAllocator = .init(gpa);
    defer room.deinit();
    var dice: Dice = .{ .state = 5 };
    var sum: u64 = 0;
    for (0..100) |_| {
        sum +%= (try Expr.grow(room.allocator(), &dice, 14)).eval();
        _ = room.reset(.retain_capacity);
    }
    return sum;
}

const none = std.math.maxInt(u32);
const Cell = struct { left: u32 = none, right: u32 = none, marked: bool = false, live: bool = false };

const Memory = struct {
    cells: []Cell,
    free: std.ArrayList(u32),
    stack: std.ArrayList(u32),
    collected: u64 = 0,

    fn reach(m: *Memory, at: u32) void {
        if (at == none or m.cells[at].marked) return;
        m.cells[at].marked = true;
        m.stack.appendAssumeCapacity(at);
    }

    noinline fn collect(m: *Memory, roots: []const u32) void {
        for (roots) |r| m.reach(r);
        while (m.stack.pop()) |at| {
            const c = m.cells[at];
            m.reach(c.left);
            m.reach(c.right);
        }
        for (m.cells, 0..) |*c, i| {
            if (c.marked) {
                c.marked = false;
            } else {
                m.collected += @intFromBool(c.live);
                c.live = false;
                m.free.appendAssumeCapacity(@intCast(i));
            }
        }
    }
};

fn collector(gpa: Allocator) !u64 {
    var m: Memory = .{ .cells = try gpa.alloc(Cell, 200000), .free = try .initCapacity(gpa, 200000), .stack = try .initCapacity(gpa, 200000) };
    @memset(m.cells, .{});
    var roots: [1000]u32 = @splat(none);
    var dice: Dice = .{ .state = 6 };
    for (0..5000000) |_| {
        const at = m.free.pop() orelse again: {
            m.collect(&roots);
            break :again m.free.pop().?;
        };
        const left = roots[dice.roll(1000)];
        const right = if (dice.roll(4) == 0) roots[dice.roll(1000)] else none;
        m.cells[at] = .{ .left = if (dice.roll(16) == 0) none else left, .right = right, .live = true };
        roots[dice.roll(1000)] = at;
        if (dice.roll(3) == 0) roots[dice.roll(1000)] = none;
    }
    return m.collected;
}

const Entity = struct {
    x: f32,
    y: f32,
    vx: f32,
    vy: f32,
    id: u32,

    fn new(dice: *Dice, id: u32) Entity {
        const x = dice.part(1000);
        const y = dice.part(1000);
        const vx = (dice.part(64) - 32) / 16;
        const vy = (dice.part(64) - 32) / 16;
        return .{ .x = x, .y = y, .vx = vx, .vy = vy, .id = id };
    }
};

fn bounce(noalias at: []f32, noalias speed: []f32) void {
    for (at, speed) |*p, *v| {
        const to = p.* + v.*;
        v.* = if (to < 0 or to > 1000) -v.* else v.*;
        p.* = to;
    }
}

fn entities(gpa: Allocator) !u64 {
    var world: std.MultiArrayList(Entity) = .empty;
    var dice: Dice = .{ .state = 8 };
    for (0..100000) |i| try world.append(gpa, .new(&dice, @intCast(i)));
    var next: u32 = 100000;
    for (0..1000) |_| {
        bounce(world.items(.x), world.items(.vx));
        bounce(world.items(.y), world.items(.vy));
        for (0..100) |_| {
            world.swapRemove(dice.roll(world.len));
            try world.append(gpa, .new(&dice, next));
            next += 1;
        }
    }
    var sum: u64 = 0;
    for (world.items(.x), world.items(.y), world.items(.id)) |x, y, id| {
        sum +%= @as(u64, @trunc(x + 2000)) *% id +% @as(u64, @trunc(y + 2000));
    }
    return sum;
}

fn writeSum(out: *std.Io.Writer, dice: *Dice, depth: usize) !void {
    if (depth == 0 or dice.roll(8) == 0) return out.print("{}", .{dice.roll(100000)});
    try out.writeByte('(');
    try writeSum(out, dice, depth - 1);
    try out.print(" {c} ", .{"+-*"[dice.roll(3)]});
    try writeSum(out, dice, depth - 1);
    try out.writeByte(')');
}

const Reader = struct {
    text: [*:0]const u8,

    fn blank(r: *Reader) void {
        while (r.text[0] == ' ') r.text += 1;
    }

    fn sum(r: *Reader) u64 {
        var a = r.product();
        while (true) {
            r.blank();
            switch (r.text[0]) {
                '+' => {
                    r.text += 1;
                    a +%= r.product();
                },
                '-' => {
                    r.text += 1;
                    a -%= r.product();
                },
                else => return a,
            }
        }
    }

    fn product(r: *Reader) u64 {
        var a = r.atom();
        while (true) {
            r.blank();
            if (r.text[0] != '*') return a;
            r.text += 1;
            a *%= r.atom();
        }
    }

    fn atom(r: *Reader) u64 {
        r.blank();
        if (r.text[0] == '(') {
            r.text += 1;
            const a = r.sum();
            r.blank();
            r.text += 1;
            return a;
        }
        var n: u64 = 0;
        while (std.ascii.isDigit(r.text[0])) : (r.text += 1) n = n *% 10 +% (r.text[0] - '0');
        return n;
    }
};

var from: std.Io.Timestamp = undefined;
var io: std.Io = undefined;

fn now() std.Io.Timestamp {
    return std.Io.Clock.awake.now(io);
}

fn parser(gpa: Allocator) !u64 {
    var text: std.Io.Writer.Allocating = .init(gpa);
    var dice: Dice = .{ .state = 3 };
    for (0..40) |_| {
        try writeSum(&text.writer, &dice, 14);
        try text.writer.writeByte('+');
    }
    try text.writer.writeAll("0");
    const all = try text.toOwnedSliceSentinel(0);
    from = now();
    var sum: u64 = 0;
    for (0..10) |_| {
        var r: Reader = .{ .text = all };
        sum = sum *% 31 +% r.sum();
    }
    return sum;
}

const Rows = struct {
    now: enum { plain, quoted, closing } = .plain,
    column: usize = 0,
    number: u64 = 0,
    total: u64 = 0,
    fields: u64 = 0,
    rows: u64 = 0,

    fn endField(r: *Rows) void {
        if (r.column == 2) r.total +%= r.number;
        r.number = 0;
        r.fields += 1;
        r.column += 1;
        r.now = .plain;
    }

    fn feed(to: *Rows, piece: []const u8) void {
        var r = to.*;
        defer to.* = r;
        for (piece) |b| {
            if (r.now == .quoted) {
                if (b == '"') r.now = .closing;
            } else switch (b) {
                '"' => r.now = .quoted,
                ',' => r.endField(),
                '\n' => {
                    r.endField();
                    r.column = 0;
                    r.rows += 1;
                },
                else => if (r.column == 2) {
                    r.number = r.number *% 10 +% (b -% '0');
                },
            }
        }
    }
};

fn stream(gpa: Allocator) !u64 {
    var text: std.Io.Writer.Allocating = .init(gpa);
    var dice: Dice = .{ .state = 2 };
    while (text.written().len < 16000000) {
        const a = dice.roll(1000);
        const b = dice.roll(100000);
        const c = dice.roll(1000000);
        try text.writer.print("name{},\"a, \"\"quoted\"\" one {}\",{},{}\n", .{ a, b, c, dice.roll(10) });
    }
    from = now();
    var rows: Rows = .{};
    for (0..4) |_| {
        var pieces = std.mem.window(u8, text.written(), 65536, 65536);
        while (pieces.next()) |piece| rows.feed(piece);
    }
    return rows.total +% rows.fields *% 1000 +% rows.rows;
}

const Timer = struct {
    at: u64,
    id: u64,

    fn order(_: void, a: Timer, b: Timer) std.math.Order {
        return std.math.order(a.at, b.at).differ() orelse std.math.order(a.id, b.id);
    }
};

fn events(gpa: Allocator) !u64 {
    var timers: std.PriorityQueue(Timer, void, Timer.order) = .empty;
    var dice: Dice = .{ .state = 12 };
    for (0..10000) |id| try timers.push(gpa, .{ .at = dice.roll(1000), .id = id });
    var count: u64 = 0;
    var sum: u64 = 0;
    for (0..3000000) |_| {
        const t = timers.pop().?;
        const wait = switch (t.id % 3) {
            0 => first: {
                count += 1;
                break :first dice.roll(1000) + 1;
            },
            1 => second: {
                sum +%= t.at;
                break :second dice.roll(100) + 1;
            },
            else => third: {
                sum ^= t.at *% t.id;
                break :third dice.roll(5000) + 1;
            },
        };
        try timers.push(gpa, .{ .at = t.at + wait, .id = t.id });
    }
    return sum +% count;
}

const Bounds = [4]f32;

noinline fn placed(m: [6]f32, b: Bounds) Bounds {
    const x = m[0] * b[0] + m[2] * b[1] + m[4];
    const y = m[1] * b[0] + m[3] * b[1] + m[5];
    const w = b[2] - b[0];
    const h = b[3] - b[1];
    const ax = m[0] * w;
    const bx = m[2] * h;
    const ay = m[1] * w;
    const by = m[3] * h;
    return .{ x + @min(ax, 0) + @min(bx, 0), y + @min(ay, 0) + @min(by, 0), x + @max(ax, 0) + @max(bx, 0), y + @max(ay, 0) + @max(by, 0) };
}

noinline fn common(a: Bounds, b: Bounds) ?Bounds {
    const r: Bounds = .{ @max(a[0], b[0]), @max(a[1], b[1]), @min(a[2], b[2]), @min(a[3], b[3]) };
    return if (r[0] < r[2] and r[1] < r[3]) r else null;
}

fn boxes(gpa: Allocator) !u64 {
    var dice: Dice = .{ .state = 21 };
    const all = try gpa.alloc(Bounds, 20000);
    for (all) |*b| {
        const x: f32 = @floatFromInt(dice.roll(1000));
        const y: f32 = @floatFromInt(dice.roll(1000));
        const w: f32 = @floatFromInt(dice.roll(100) + 1);
        const h: f32 = @floatFromInt(dice.roll(100) + 1);
        b.* = .{ x, y, x + w, y + h };
    }
    var total: u64 = 0;
    for (0..200) |round| {
        const turn: [6]f32 = .{ 0.5, 0.25, -0.125, 0.75, @floatFromInt(round & 31), 2 };
        const window: Bounds = .{ 100, 100, 500, 500 + @as(f32, @floatFromInt(round)) };
        var area: f64 = 0;
        for (all) |b| if (common(placed(turn, b), window)) |r| {
            area += @as(f64, r[2] - r[0]) * @as(f64, r[3] - r[1]);
        };
        total +%= @as(u64, @intFromFloat(area * 64)) ^ round;
    }
    return total;
}

pub fn main(init: std.process.Init) !void {
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    io = init.io;
    const gpa = init.gpa;
    const Part = enum { interpreter, callbacks, shapes, tree, arena, collector, entities, parser, stream, events, boxes };
    from = now();
    const sum = switch (std.meta.stringToEnum(Part, args[1]).?) {
        .interpreter => interpreter(),
        .callbacks => try callbacks(gpa),
        .shapes => try shapes(gpa),
        .tree => try tree(gpa),
        .arena => try arena(gpa),
        .collector => try collector(gpa),
        .entities => try entities(gpa),
        .parser => try parser(gpa),
        .stream => try stream(gpa),
        .events => try events(gpa),
        .boxes => try boxes(gpa),
    };
    const nanos: f64 = @floatFromInt(from.durationTo(now()).nanoseconds);
    var room: [256]u8 = undefined;
    var file: std.Io.File.Writer = .init(.stdout(), io, &room);
    try file.interface.print("{s} {d:.3} ms\n", .{ args[1], nanos / 1e6 });
    try file.interface.flush();
    std.debug.print("{}\n", .{sum});
}
