const std = @import("std");
const common = @import("common.zig");

noinline fn leaf(x: u64) error{Bad}!u64 {
    if (x == 0x1234567) return error.Bad;
    return x *% 0x9E3779B97F4A7C15;
}

noinline fn mid(x: u64) error{Bad}!u64 {
    const a = try leaf(x);
    const b = try leaf(a ^ 1);
    return a +% b;
}

noinline fn top(x: u64) error{Bad}!u64 {
    const a = try mid(x);
    const b = try mid(x +% 1);
    return a ^ b;
}

noinline fn risky(x: u64) error{ Zero, Big }!u64 {
    if (x % 3 == 0) return error.Zero;
    if (x % 3 == 1) return error.Big;
    return x;
}

noinline fn pass(x: u64) error{ Zero, Big }!u64 {
    return try risky(x) + 1;
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 0);
    var h: u64 = 1;
    if (run.size > 0) {
        for (0..200000000) |i| h +%= pass(i) catch |e| if (e == error.Big) i ^ 1 else i;
    } else {
        for (0..50000000) |_| h = try top(h);
    }
    try run.out.print("{}\n", .{h});
    try run.out.flush();
}
