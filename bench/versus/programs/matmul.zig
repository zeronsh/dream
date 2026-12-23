const std = @import("std");
const common = @import("common.zig");

fn filled(gpa: std.mem.Allocator, n: usize, seed: f64) ![]f64 {
    const m = try gpa.alloc(f64, n * n);
    for (0..n) |i| {
        for (0..n) |j| m[i * n + j] = seed * (@as(f64, @floatFromInt(i)) - @as(f64, @floatFromInt(j))) * @as(f64, @floatFromInt(i + j));
    }
    return m;
}

fn multiply(noalias a: []const f64, noalias b: []const f64, noalias c: []f64, n: usize) void {
    for (0..n) |i| {
        const row = c[i * n ..][0..n];
        for (0..n) |k| {
            const x = a[i * n + k];
            for (row, b[k * n ..][0..n]) |*o, y| o.* += x * y;
        }
    }
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 500);
    const n = run.size;
    const wide: f64 = @floatFromInt(n);
    const seed = 1.0 / wide / wide;
    const a = try filled(run.gpa, n, seed);
    defer run.gpa.free(a);
    const b = try filled(run.gpa, n, seed);
    defer run.gpa.free(b);
    const c = try run.gpa.alloc(f64, n * n);
    defer run.gpa.free(c);
    @memset(c, 0);
    multiply(a, b, c, n);
    var trace: f64 = 0;
    for (0..n) |i| trace += c[i * n + i];
    try run.out.print("{d:.9} {d:.9}\n", .{ c[n / 2 * n + n / 2], trace });
    try run.out.flush();
}
