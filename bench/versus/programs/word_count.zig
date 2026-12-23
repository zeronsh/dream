const std = @import("std");
const common = @import("common.zig");

const syllables = [_][]const u8{ "ka", "lo", "mi", "ter", "ran", "su", "vel", "o", "den", "pha", "ri", "quo", "ax", "ne", "bur", "yl" };
const Word = struct { text: []const u8, count: u32 };

fn writeText(gpa: std.mem.Allocator, size: usize) !std.ArrayList(u8) {
    var dice: common.Dice = .{ .state = 42 };
    var text: std.ArrayList(u8) = try .initCapacity(gpa, size + 64);
    while (text.items.len < size) {
        const rarity = dice.roll(4) + 1;
        for (0..rarity) |_| text.appendSliceAssumeCapacity(syllables[dice.roll(16)]);
        text.appendAssumeCapacity(if (dice.roll(12) == 0) '\n' else ' ');
    }
    return text;
}

fn oftener(_: void, a: Word, b: Word) bool {
    if (a.count != b.count) return a.count > b.count;
    return std.mem.lessThan(u8, a.text, b.text);
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 16000000);
    var text = try writeText(run.gpa, run.size);
    defer text.deinit(run.gpa);
    var counts: std.StringHashMapUnmanaged(u32) = .empty;
    defer counts.deinit(run.gpa);
    var tokens = std.mem.tokenizeAny(u8, text.items, " \n");
    while (tokens.next()) |word| {
        const place = try counts.getOrPutValue(run.gpa, word, 0);
        place.value_ptr.* += 1;
    }
    var words: std.ArrayList(Word) = try .initCapacity(run.gpa, counts.count());
    defer words.deinit(run.gpa);
    var entries = counts.iterator();
    while (entries.next()) |e| words.appendAssumeCapacity(.{ .text = e.key_ptr.*, .count = e.value_ptr.* });
    std.mem.sort(Word, words.items, {}, oftener);
    try run.out.print("{} different words\n", .{words.items.len});
    for (words.items[0..@min(10, words.items.len)]) |w| try run.out.print("{} {s}\n", .{ w.count, w.text });
    try run.out.flush();
}
