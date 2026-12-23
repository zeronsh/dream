const std = @import("std");
const common = @import("common.zig");

fn flips(perm: [16]u8) u32 {
    var p = perm;
    var count: u32 = 0;
    while (p[0] != 0) : (count += 1) {
        var lo: usize = 0;
        var hi: usize = p[0];
        while (lo < hi) {
            std.mem.swap(u8, &p[lo], &p[hi]);
            lo += 1;
            hi -= 1;
        }
    }
    return count;
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 10);
    const n = run.size;
    var perm: [16]u8 = @splat(0);
    for (0..n) |i| perm[i] = @intCast(i);
    var count: [16]usize = @splat(0);
    var most: u32 = 0;
    var checksum: i64 = 0;
    var index: u32 = 0;
    var r = n;
    turns: while (true) {
        while (r > 1) : (r -= 1) count[r - 1] = r;
        const f = flips(perm);
        most = @max(most, f);
        checksum += if (index % 2 == 0) @as(i64, f) else -@as(i64, f);
        index += 1;
        while (true) {
            if (r == n) break :turns;
            const first = perm[0];
            for (0..r) |i| perm[i] = perm[i + 1];
            perm[r] = first;
            count[r] -= 1;
            if (count[r] > 0) break;
            r += 1;
        }
    }
    try run.out.print("{}\nPfannkuchen({}) = {}\n", .{ checksum, n, most });
    try run.out.flush();
}
