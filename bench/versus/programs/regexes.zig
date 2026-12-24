const std = @import("std");
const common = @import("common.zig");

const Span = struct { start: usize, end: usize };

fn isLetter(b: u8) bool {
    return b >= 'a' and b <= 'z';
}

fn findEmail(text: []const u8, from: usize) ?Span {
    var i = from;
    while (i < text.len) {
        while (i < text.len and !isLetter(text[i])) i += 1;
        const begin = i;
        while (i < text.len and isLetter(text[i])) i += 1;
        if (i == text.len or text[i] != '@') continue;
        var end = i + 1;
        while (end < text.len and isLetter(text[end])) end += 1;
        if (end > i + 1 and std.mem.startsWith(u8, text[end..], ".com")) return .{ .start = begin, .end = end + 4 };
    }
    return null;
}

fn writeText(gpa: std.mem.Allocator, size: usize) !std.ArrayList(u8) {
    var dice: common.Dice = .{ .state = 23 };
    var text: std.ArrayList(u8) = try .initCapacity(gpa, size + 64);
    while (text.items.len < size) {
        for (0..dice.roll(8) + 1) |_| text.appendAssumeCapacity('a' + @as(u8, @intCast(dice.roll(26))));
        text.appendSliceAssumeCapacity(switch (dice.roll(40)) {
            0 => "@example.com ",
            1 => "@example.org ",
            2 => "@nowhere ",
            3 => ".\n",
            else => " ",
        });
    }
    return text;
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 16000000);
    var text = try writeText(run.gpa, run.size);
    defer text.deinit(run.gpa);
    var count: usize = 0;
    var length: usize = 0;
    var h: u64 = 0;
    for (0..5) |_| {
        var at: usize = 0;
        while (findEmail(text.items, at)) |found| {
            count += 1;
            length += found.end - found.start;
            h = h *% 31 +% text.items[found.start];
            at = found.end;
        }
    }
    try run.out.print("{} {} {}\n", .{ count, length, h });
    try run.out.flush();
}
