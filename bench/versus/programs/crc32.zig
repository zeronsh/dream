const std = @import("std");
const common = @import("common.zig");

const tables: [8][256]u32 = made: {
    @setEvalBranchQuota(20000);
    var t: [8][256]u32 = undefined;
    for (0..256) |i| {
        var c: u32 = i;
        for (0..8) |_| c = if (c & 1 != 0) c >> 1 ^ 0xedb88320 else c >> 1;
        t[0][i] = c;
    }
    for (0..256) |i| {
        for (1..8) |k| t[k][i] = t[k - 1][i] >> 8 ^ t[0][t[k - 1][i] & 255];
    }
    break :made t;
};

fn crc32(data: []const u8) u32 {
    var c: u32 = 0xffffffff;
    var rest = data;
    while (rest.len >= 8) : (rest = rest[8..]) {
        const a = c ^ std.mem.readInt(u32, rest[0..4], .little);
        c = tables[7][a & 255] ^ tables[6][a >> 8 & 255] ^ tables[5][a >> 16 & 255] ^ tables[4][a >> 24] ^
            tables[3][rest[4]] ^ tables[2][rest[5]] ^ tables[1][rest[6]] ^ tables[0][rest[7]];
    }
    for (rest) |b| c = tables[0][(c ^ b) & 255] ^ c >> 8;
    return ~c;
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 200000000);
    const data = try run.gpa.alloc(u8, run.size);
    defer run.gpa.free(data);
    for (data, 0..) |*b, i| b.* = @truncate(i *% 31 +% (i >> 8));
    try run.out.print("{x:0>8}\n", .{crc32(data)});
    try run.out.flush();
}
