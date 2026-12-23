const std = @import("std");
const common = @import("common.zig");

fn before(_: void, a: []const u8, b: []const u8) bool {
    return std.mem.lessThan(u8, a, b);
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 300000);
    var arena: std.heap.ArenaAllocator = .init(run.gpa);
    defer arena.deinit();
    var dice: common.Dice = .{ .state = 9 };
    const words = try run.gpa.alloc([]const u8, run.size);
    for (words) |*w| {
        const text = try arena.allocator().alloc(u8, dice.roll(16) + 4);
        for (text) |*b| b.* = 'a' + @as(u8, @intCast(dice.roll(26)));
        w.* = text;
    }
    std.mem.sort([]const u8, words, {}, before);
    var h: u64 = 0;
    for (words) |w| h = h *% 31 +% (@as(u64, w[0]) * 256 + w[3]) +% w.len;
    try run.out.print("{s} {s} {s} {}\n", .{ words[0], words[run.size / 2], words[run.size - 1], h });
    try run.out.flush();
}
