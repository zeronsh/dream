const std = @import("std");
const common = @import("common.zig");

const Stats = struct {
    count: u64 = 0,
    total_ms: u64 = 0,
    max_ms: u32 = 0,
    slow: u64 = 0,

    fn add(s: *Stats, ms: u32) void {
        s.count += 1;
        s.total_ms += ms;
        s.max_ms = @max(s.max_ms, ms);
        if (ms >= 900) s.slow += 1;
    }
};

const Path = struct { path: []const u8, stats: Stats };
const Report = struct { skipped: u64, all: Stats, paths: []const Path };
const Line = struct { path: []const u8, ms: u32 };

fn parse(line: []const u8) !Line {
    var parts = std.mem.splitScalar(u8, line, ' ');
    _ = parts.next();
    const path = parts.next() orelse return error.Truncated;
    if (parts.peek() == null) return error.Truncated;
    return .{ .path = path, .ms = try std.fmt.parseInt(u32, parts.rest(), 10) };
}

fn byPath(_: void, a: Path, b: Path) bool {
    return std.mem.lessThan(u8, a.path, b.path);
}

fn analyze(gpa: std.mem.Allocator, text: []const u8) !Report {
    var report: Report = .{ .skipped = 0, .all = .{}, .paths = &.{} };
    var paths: std.StringHashMapUnmanaged(Stats) = .empty;
    defer paths.deinit(gpa);
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        const found = parse(line) catch {
            if (line.len > 0) report.skipped += 1;
            continue;
        };
        report.all.add(found.ms);
        const place = try paths.getOrPutValue(gpa, found.path, .{});
        place.value_ptr.add(found.ms);
    }
    var sorted: std.ArrayList(Path) = .empty;
    var entries = paths.iterator();
    while (entries.next()) |e| try sorted.append(gpa, .{ .path = e.key_ptr.*, .stats = e.value_ptr.* });
    std.mem.sortUnstable(Path, sorted.items, {}, byPath);
    report.paths = try sorted.toOwnedSlice(gpa);
    return report;
}

fn writeLog(gpa: std.mem.Allocator, count: usize) ![]u8 {
    const methods = [_][]const u8{ "GET", "POST", "PUT", "DELETE" };
    const parts = [_][]const u8{ "users", "orders", "cart", "search", "login", "items", "static", "health" };
    var dice: common.Dice = .{ .state = 7 };
    var text: std.Io.Writer.Allocating = .init(gpa);
    const w = &text.writer;
    for (0..count) |_| {
        try w.writeAll(methods[dice.roll(4)]);
        try w.writeAll(" /");
        try w.writeAll(parts[dice.roll(8)]);
        try w.writeByte('/');
        try w.writeAll(parts[dice.roll(8)]);
        if (dice.roll(100) == 0) try w.writeAll(" broken\n") else try w.print(" {}\n", .{dice.roll(1000)});
    }
    return text.toOwnedSlice();
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 1500000);
    const text = try writeLog(run.gpa, run.size);
    defer run.gpa.free(text);
    try std.json.Stringify.value(try analyze(run.gpa, text), .{}, run.out);
    try run.out.writeByte('\n');
    try run.out.flush();
}
