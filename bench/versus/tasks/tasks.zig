const std = @import("std");
const Io = std.Io;

fn mix(start: u64, turns: usize) u64 {
    var x = start;
    for (0..turns) |_| {
        x = x *% 6364136223846793005 +% 1442695040888963407;
        x ^= x >> 29;
    }
    return x;
}

fn collatz(start: u64) u64 {
    var x = start;
    var steps: u64 = 0;
    while (x != 1) : (steps += 1) x = if (x & 1 == 1) 3 * x + 1 else x >> 1;
    return steps;
}

var io: Io = undefined;
var out: *Io.Writer = undefined;
var from: Io.Timestamp = undefined;

fn line(name: []const u8, times: f64, unit: []const u8) !void {
    const nanos: f64 = @floatFromInt(from.durationTo(Io.Clock.awake.now(io)).nanoseconds);
    try out.print("{s} {d:.3} {s}\n", .{ name, nanos / times, unit });
}

fn nothing() void {}

fn same(i: u64) u64 {
    return i;
}

fn feed(queue: *Io.Queue(u64), n: u64) void {
    for (0..n) |i| queue.putOneUncancelable(io, i) catch return;
    queue.close(io);
}

fn drain(queue: *Io.Queue(u64)) u64 {
    var total: u64 = 0;
    while (true) total += queue.getOneUncancelable(io) catch return total;
}

var lock: Io.Mutex = .init;
var count: u64 = 0;

fn locker(n: usize) void {
    for (0..n) |_| {
        lock.lockUncancelable(io);
        defer lock.unlock(io);
        count += 1;
        std.mem.doNotOptimizeAway(&count);
    }
}

const Kind = enum { small, big, uneven };

fn part(kind: Kind, items: []const u64, next: *std.atomic.Value(usize), sum: *std.atomic.Value(u64)) void {
    const grain: usize = switch (kind) {
        .small => 8,
        .big => 65536,
        .uneven => 1024,
    };
    var mine: u64 = 0;
    while (true) {
        const at = next.fetchAdd(grain, .monotonic);
        if (at >= items.len) break;
        for (items[at..@min(items.len, at + grain)]) |x| mine +%= switch (kind) {
            .small => mix(x, 32),
            .big => mix(x, 4),
            .uneven => collatz(x),
        };
    }
    _ = sum.fetchAdd(mine, .monotonic);
}

fn spread(kind: Kind, items: []const u64) !u64 {
    var next: std.atomic.Value(usize) = .init(0);
    var sum: std.atomic.Value(u64) = .init(0);
    var group: Io.Group = .init;
    for (1..8) |_| group.async(io, part, .{ kind, items, &next, &sum });
    part(kind, items, &next, &sum);
    try group.await(io);
    return sum.load(.monotonic);
}

pub fn main(init: std.process.Init) !void {
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    io = init.io;
    var room: [4096]u8 = undefined;
    var file: Io.File.Writer = .init(.stdout(), io, &room);
    out = &file.interface;
    const what = args[1];
    var total: u64 = 0;
    from = Io.Clock.awake.now(io);
    const Part = enum { thread_start, spawn_and_wait, a_thousand_tasks, channel, channel_of_threads, lock_alone, lock_crowd, spread_small, spread_big, spread_uneven };
    switch (std.meta.stringToEnum(Part, what).?) {
        .thread_start => {
            for (0..10000) |_| (try std.Thread.spawn(.{}, nothing, .{})).join();
            try line(what, 1e7, "us");
        },
        .spawn_and_wait => {
            for (0..1000000) |i| {
                var future = io.async(same, .{i});
                total += future.await(io);
            }
            try line(what, 1e6, "ns");
        },
        .a_thousand_tasks => {
            for (0..200) |_| {
                var group: Io.Group = .init;
                for (0..1000) |_| group.async(io, nothing, .{});
                try group.await(io);
            }
            try line(what, 2e5, "ns");
        },
        .channel, .channel_of_threads => |which| {
            const n: u64 = if (which == .channel) 2000000 else 1000000;
            var slots: [64]u64 = undefined;
            var queue: Io.Queue(u64) = .init(&slots);
            var feeder = try io.concurrent(feed, .{ &queue, n });
            total = drain(&queue);
            feeder.await(io);
            try line(what, @floatFromInt(n), "ns");
        },
        .lock_alone => {
            locker(20000000);
            try line(what, 2e7, "ns");
        },
        .lock_crowd => {
            var threads: [8]std.Thread = undefined;
            for (&threads) |*t| t.* = try .spawn(.{}, locker, .{500000});
            for (threads) |t| t.join();
            try line(what, 4e6, "ns");
        },
        .spread_small, .spread_big, .spread_uneven => |which| {
            const kind: Kind = if (which == .spread_small) .small else if (which == .spread_big) .big else .uneven;
            const n: usize = if (kind == .small) 64 else if (kind == .big) 16000000 else 2000000;
            const items = try init.gpa.alloc(u64, n);
            for (items, 1..) |*x, i| x.* = i;
            total = try spread(kind, items);
            const turns: usize = if (n == 64) 20000 else 5;
            from = Io.Clock.awake.now(io);
            for (0..turns) |i| {
                items[0] = i + 1;
                total +%= try spread(kind, items);
            }
            if (n == 64) try line(what, 2e7, "us") else try line(what, 5e6, "ms");
        },
    }
    try out.flush();
    std.debug.print("{}\n", .{total +% count});
}
