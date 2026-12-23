const std = @import("std");
const Io = std.Io;
const Dir = Io.Dir;

const folders = 80;
const files = 100;
const size = 2000;
const large = 256 << 20;

fn told(io: Io, out: *Io.Writer, name: []const u8, from: *Io.Timestamp) !void {
    const to = Io.Clock.awake.now(io);
    const nanos: f64 = @floatFromInt(from.durationTo(to).nanoseconds);
    try out.print("{s} {d} ms\n", .{ name, nanos / 1e6 });
    from.* = Io.Clock.awake.now(io);
}

fn walk(io: Io, dir: Dir) !u64 {
    var total: u64 = 0;
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind == .directory) {
            var inner = try dir.openDir(io, entry.name, .{ .iterate = true });
            defer inner.close(io);
            total += try walk(io, inner);
        } else total += (try dir.statFile(io, entry.name, .{})).size;
    }
    return total;
}

pub fn main(init: std.process.Init) !void {
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    const io = init.io;
    const gpa = init.gpa;
    var room: [1000]u8 = undefined;
    var said: [1000]u8 = undefined;
    var stdout = Io.File.stdout().writer(io, &said);
    const out = &stdout.interface;
    var place = try Dir.cwd().openDir(io, args[2], .{});
    try place.deleteTree(io, "zig");
    try place.createDirPath(io, "zig");
    var at = try place.openDir(io, "zig", .{ .iterate = true });
    var block: [65536]u8 = undefined;
    for (&block, 0..) |*b, i| b.* = @intCast(i % 251);
    var sum: u64 = 0;
    var from = Io.Clock.awake.now(io);
    for (0..folders) |d| {
        try at.createDir(io, try std.fmt.bufPrint(&room, "d{d}", .{d}), .default_dir);
        for (0..files) |f| try at.writeFile(io, .{ .sub_path = try std.fmt.bufPrint(&room, "d{d}/f{d}", .{ d, f }), .data = block[0..size] });
    }
    try told(io, out, "write_small", &from);
    for (0..5) |_| {
        var again = try place.openDir(io, "zig", .{ .iterate = true });
        defer again.close(io);
        sum += try walk(io, again);
    }
    try told(io, out, "walk", &from);
    for (0..5) |_| for (0..folders) |d| for (0..files) |f| {
        const text = try at.readFileAlloc(io, try std.fmt.bufPrint(&room, "d{d}/f{d}", .{ d, f }), gpa, .unlimited);
        defer gpa.free(text);
        sum += text.len + text[f];
    };
    try told(io, out, "read_small", &from);
    at.close(io);
    try place.deleteTree(io, "zig");
    try told(io, out, "remove_small", &from);
    try place.createDirPath(io, "zig");
    at = try place.openDir(io, "zig", .{});
    from = Io.Clock.awake.now(io);
    {
        const file = try at.createFile(io, "large", .{});
        defer file.close(io);
        for (0..large / block.len) |_| try file.writeStreamingAll(io, &block);
    }
    try told(io, out, "write_large", &from);
    {
        const file = try at.openFile(io, "large", .{});
        defer file.close(io);
        while (true) {
            const n = file.readStreaming(io, &.{&block}) catch |e| if (e == error.EndOfStream) break else return e;
            if (n == 0) break;
            sum += n + block[0];
        }
    }
    try told(io, out, "read_large", &from);
    try at.copyFile("large", at, "copy", io, .{});
    try told(io, out, "copy_large", &from);
    sum += (try at.statFile(io, "copy", .{})).size;
    from = Io.Clock.awake.now(io);
    {
        const file = try at.createFile(io, "lines", .{});
        defer file.close(io);
        var writer = file.writer(io, &block);
        for (0..3000000) |i| try writer.interface.print("line {d}\n", .{i});
        try writer.interface.flush();
    }
    try told(io, out, "write_lines", &from);
    sum += (try at.statFile(io, "lines", .{})).size;
    at.close(io);
    try place.deleteTree(io, "zig");
    try out.flush();
    std.debug.print("{d}\n", .{sum});
}
