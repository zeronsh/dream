const std = @import("std");
const common = @import("common.zig");

fn place(all: u32, columns: u32, left: u32, right: u32) u64 {
    if (columns == all) return 1;
    var free = all & ~(columns | left | right);
    var found: u64 = 0;
    while (free != 0) {
        const bit = free & -%free;
        free ^= bit;
        found += place(all, columns | bit, (left | bit) << 1, (right | bit) >> 1);
    }
    return found;
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 13);
    try run.out.print("{}\n", .{place((@as(u32, 1) << @intCast(run.size)) - 1, 0, 0, 0)});
    try run.out.flush();
}
