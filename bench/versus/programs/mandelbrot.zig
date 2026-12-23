const std = @import("std");
const common = @import("common.zig");

fn escapes(cr: f64, ci: f64, most: u32) u32 {
    var zr: f64 = 0;
    var zi: f64 = 0;
    for (0..most) |i| {
        const rr = zr * zr;
        const ii = zi * zi;
        if (rr + ii > 4.0) return @intCast(i);
        zi = 2.0 * zr * zi + ci;
        zr = rr - ii + cr;
    }
    return most;
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 1200);
    const scale = 2.0 / @as(f64, @floatFromInt(run.size));
    var inside: u32 = 0;
    var total: u64 = 0;
    for (0..run.size) |y| {
        const ci = @as(f64, @floatFromInt(y)) * scale - 1.0;
        for (0..run.size) |x| {
            const steps = escapes(@as(f64, @floatFromInt(x)) * scale - 1.5, ci, 100);
            if (steps == 100) inside += 1;
            total += steps;
        }
    }
    try run.out.print("{} {}\n", .{ inside, total });
    try run.out.flush();
}
