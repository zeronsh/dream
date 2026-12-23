const std = @import("std");
const common = @import("common.zig");

fn digest(xs: []const i64) u64 {
    var h: u64 = 0;
    for (xs) |x| h = h *% 31 +% @as(u64, @bitCast(x));
    return h;
}

fn next(dice: *common.Dice) u64 {
    const state = dice.next();
    return state ^ state >> 29;
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 1000000);
    var dice: common.Dice = .{ .state = 5 };
    var lists: [3][]i64 = undefined;
    for (&lists) |*l| l.* = try run.gpa.alloc(i64, run.size);
    for (lists[0]) |*x| x.* = @bitCast(next(&dice));
    for (lists[1]) |*x| x.* = @intCast(next(&dice) % 1000000);
    for (lists[2], 0..) |*x, i| x.* = @intCast(if (i % 100 == 0) next(&dice) % 1000000 else i);
    for (lists) |l| std.mem.sortUnstable(i64, l, {}, std.sort.asc(i64));
    try run.out.print("{} {} {}\n", .{ digest(lists[0]), digest(lists[1]), digest(lists[2]) });
    try run.out.flush();
}
