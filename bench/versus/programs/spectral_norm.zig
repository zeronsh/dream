const std = @import("std");
const common = @import("common.zig");

fn entry(i: usize, j: usize) f64 {
    return 1.0 / @as(f64, @floatFromInt((i + j) * (i + j + 1) / 2 + i + 1));
}

fn times(noalias x: []const f64, noalias out: []f64) void {
    for (out, 0..) |*o, i| {
        var sum: f64 = 0;
        for (x, 0..) |v, j| sum += entry(i, j) * v;
        o.* = sum;
    }
}

fn timesTransposed(noalias x: []const f64, noalias out: []f64) void {
    for (out, 0..) |*o, i| {
        var sum: f64 = 0;
        for (x, 0..) |v, j| sum += entry(j, i) * v;
        o.* = sum;
    }
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 2000);
    const u = try run.gpa.alloc(f64, run.size);
    const v = try run.gpa.alloc(f64, run.size);
    const between = try run.gpa.alloc(f64, run.size);
    @memset(u, 1.0);
    for (0..10) |_| {
        times(u, between);
        timesTransposed(between, v);
        times(v, between);
        timesTransposed(between, u);
    }
    var uv: f64 = 0;
    var vv: f64 = 0;
    for (u, v) |a, b| {
        uv += a * b;
        vv += b * b;
    }
    try run.out.print("{d:.9}\n", .{@sqrt(uv / vv)});
    try run.out.flush();
}
