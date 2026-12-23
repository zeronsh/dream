const std = @import("std");
const common = @import("common.zig");

fn page(gpa: std.mem.Allocator, rows: usize, seed: u64) ![]u8 {
    var dice: common.Dice = .{ .state = seed };
    var text: std.Io.Writer.Allocating = .init(gpa);
    const w = &text.writer;
    try w.writeAll("<table>\n");
    for (0..rows) |i| {
        const state = dice.next();
        const kind = if (state >> 40 & 1 == 0) "even" else "odd";
        try w.print("<tr class=\"{s}\"><td>{}</td><td>{}</td><td>", .{ kind, i, state >> 33 });
        for (0..4) |k| {
            if (k > 0) try w.writeByte(',');
            try w.print("{x:0>2}", .{state >> @intCast(k * 8) & 255});
        }
        try w.writeAll("</td></tr>\n");
    }
    try w.writeAll("</table>\n");
    return text.toOwnedSlice();
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 200000);
    var length: usize = 0;
    var commas: usize = 0;
    var h: u64 = 0;
    for (1..11) |seed| {
        const text = try page(run.gpa, run.size, seed);
        defer run.gpa.free(text);
        length += text.len;
        for (text) |b| {
            if (b == ',') commas += 1;
            h = h *% 31 +% b;
        }
    }
    try run.out.print("{} {} {}\n", .{ length, commas, h });
    try run.out.flush();
}
