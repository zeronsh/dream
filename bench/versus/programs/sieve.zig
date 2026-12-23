const std = @import("std");
const common = @import("common.zig");

fn primes(gpa: std.mem.Allocator, limit: usize) !usize {
    const composite = try gpa.alloc(bool, limit + 1);
    defer gpa.free(composite);
    @memset(composite, false);
    var count: usize = 0;
    for (2..limit + 1) |i| {
        if (composite[i]) continue;
        count += 1;
        var k = i * i;
        while (k <= limit) : (k += i) composite[k] = true;
    }
    return count;
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 20000000);
    try run.out.print("{}\n", .{try primes(run.gpa, run.size)});
    try run.out.flush();
}
