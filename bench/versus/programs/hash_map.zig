const std = @import("std");
const common = @import("common.zig");

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 1000000);
    var map: std.AutoHashMapUnmanaged(u64, u64) = .empty;
    defer map.deinit(run.gpa);
    var dice: common.Dice = .{ .state = 1 };
    for (0..run.size) |i| try map.put(run.gpa, dice.next() >> 20, i);
    var found: u64 = 0;
    var sum: u64 = 0;
    for (0..4) |round| {
        dice = .{ .state = 1 + round % 2 };
        for (0..run.size) |_| {
            if (map.get(dice.next() >> 20)) |v| {
                found += 1;
                sum += v;
            }
        }
    }
    dice = .{ .state = 1 };
    for (0..run.size) |i| {
        const key = dice.next() >> 20;
        if (i % 2 == 0) {
            _ = map.remove(key);
        } else {
            const place = try map.getOrPutValue(run.gpa, key, 0);
            place.value_ptr.* += 1;
        }
    }
    var left: u64 = 0;
    var entries = map.iterator();
    while (entries.next()) |e| left +%= e.key_ptr.* ^ e.value_ptr.*;
    try run.out.print("{} {} {} {}\n", .{ found, sum, map.count(), left });
    try run.out.flush();
}
