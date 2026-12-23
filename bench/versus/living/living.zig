const std = @import("std");

const Dice = struct {
    state: u64,

    fn next(dice: *Dice) u64 {
        dice.state = dice.state *% 6364136223846793005 +% 1442695040888963407;
        return dice.state;
    }

    fn roll(dice: *Dice, sides: u64) u64 {
        return (dice.next() >> 33) % sides;
    }
};

var out: *std.Io.Writer = undefined;
var io: std.Io = undefined;

fn now() u64 {
    return @intCast(std.Io.Clock.awake.now(io).nanoseconds);
}

fn us(nanos: anytype) f64 {
    return @as(f64, @floatFromInt(nanos)) / 1000;
}

const Each = struct {
    nanos: []u32,
    from: u64,
    before: u64,

    fn init(gpa: std.mem.Allocator, n: usize) !Each {
        const nanos = try gpa.alloc(u32, n);
        @memset(nanos, 1);
        const from = now();
        return .{ .nanos = nanos, .from = from, .before = from };
    }

    fn done(each: *Each, i: usize) void {
        const t = now();
        each.nanos[i] = @truncate(t - each.before);
        each.before = t;
    }

    fn report(each: *Each, name: []const u8) !void {
        const n = each.nanos.len;
        const total = us(each.before - each.from) * 1000;
        std.mem.sortUnstable(u32, each.nanos, {}, std.sort.asc(u32));
        try out.print("{s}/mean {d:.3} ns\n", .{ name, total / @as(f64, @floatFromInt(n)) });
        try out.print("{s}/one_in_1000 {} ns\n", .{ name, each.nanos[n - 1 - n / 1000] });
        try out.print("{s}/one_in_1000000 {} ns\n", .{ name, each.nanos[n - 1 - n / 1000000] });
        try out.print("{s}/worst {d:.1} us\n", .{ name, us(each.nanos[n - 1]) });
    }
};

fn maps(gpa: std.mem.Allocator) !void {
    var each: Each = try .init(gpa, 2000000);
    var map: std.AutoHashMapUnmanaged(u64, u64) = .empty;
    var dice: Dice = .{ .state = 1 };
    for (0..each.nanos.len) |i| {
        try map.put(gpa, dice.next() >> 20, 1);
        each.done(i);
    }
    try each.report("map_insert");
    if (map.count() == 0) try out.print("empty\n", .{});
}

fn lists(gpa: std.mem.Allocator) !void {
    var each: Each = try .init(gpa, 4000000);
    var list: std.ArrayList(u64) = .empty;
    for (0..each.nanos.len) |i| {
        try list.append(gpa, each.before);
        each.done(i);
    }
    try each.report("list_push");
    if (list.items[0] == 0) try out.print("empty\n", .{});
}

fn size(dice: *Dice) usize {
    if (dice.roll(1000) == 0) return 65536 + dice.roll(1 << 20);
    const kind = @as(u64, 16) << @intCast(dice.roll(9));
    return kind + dice.roll(kind);
}

fn allocs(gpa: std.mem.Allocator) !void {
    var each: Each = try .init(gpa, 2000000);
    const held = try gpa.alloc([]u8, 100000);
    @memset(held, &.{});
    var dice: Dice = .{ .state = 7 };
    for (0..each.nanos.len) |i| {
        const at = dice.roll(100000);
        const block = try gpa.alloc(u8, size(&dice));
        block[0] = 1;
        gpa.free(held[at]);
        held[at] = block;
        each.done(i);
    }
    try each.report("allocate_and_free");
}

fn sleeps() !void {
    var each: [300]u64 = undefined;
    for (&each) |*late| {
        const before = now();
        try io.sleep(.fromMilliseconds(1), .awake);
        late.* = now() - before - 1000000;
    }
    std.mem.sortUnstable(u64, &each, {}, std.sort.asc(u64));
    try out.print("sleep_late/typical {d:.1} us\n", .{us(each[150])});
    try out.print("sleep_late/one_in_100 {d:.1} us\n", .{us(each[297])});
}

fn filled(gpa: std.mem.Allocator, dice: *Dice, round: u64) ![]u8 {
    const kind = @as(u64, 16) << @intCast((dice.roll(5) + round) % 7);
    const block = try gpa.alloc(u8, kind + dice.roll(kind));
    @memset(block, 1);
    return block;
}

fn resident(name: []const u8) !void {
    var room: [100]u8 = undefined;
    const text = try std.Io.Dir.cwd().readFile(io, "/proc/self/statm", &room);
    var words = std.mem.splitScalar(u8, text, ' ');
    _ = words.next();
    const pages = try std.fmt.parseFloat(f64, words.next().?);
    try out.print("{s} {d:.1} MB\n", .{ name, pages * 4096 / 1048576 });
}

fn change(gpa: std.mem.Allocator) !void {
    var dice: Dice = .{ .state = 5 };
    const held = try gpa.alloc([]u8, 500000);
    for (held) |*one| one.* = try filled(gpa, &dice, 0);
    try resident("filled");
    const from = now();
    for (1..13) |round| {
        for (0..250000) |_| {
            const at = dice.roll(500000);
            const fresh = try filled(gpa, &dice, round);
            gpa.free(held[at]);
            held[at] = fresh;
        }
    }
    try out.print("change_time {d:.2} ns\n", .{us(now() - from) / 3e3});
    try resident("after_change");
    for (held, 0..) |one, i| if (i % 10 != 0) gpa.free(one);
    try resident("a_tenth_kept");
    for (held, 0..) |one, i| if (i % 10 == 0) gpa.free(one);
    gpa.free(held);
    try io.sleep(.fromMilliseconds(300), .awake);
    try resident("all_freed");
}

pub fn main(init: std.process.Init) !void {
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    var room: [4096]u8 = undefined;
    var file: std.Io.File.Writer = .init(.stdout(), init.io, &room);
    out = &file.interface;
    io = init.io;
    const what = std.meta.stringToEnum(enum { map, list, alloc, sleep, change }, args[1]) orelse .change;
    switch (what) {
        .map => try maps(init.gpa),
        .list => try lists(init.gpa),
        .alloc => try allocs(init.gpa),
        .sleep => try sleeps(),
        .change => try change(init.gpa),
    }
    try out.flush();
}
