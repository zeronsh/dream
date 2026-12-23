const std = @import("std");
const Allocator = std.mem.Allocator;

const User = struct { screen_name: []const u8, followers_count: u64 };
const Status = struct { id: u64, text: []const u8, user: User, retweet_count: u64 };
const Timeline = struct { statuses: []const Status };

fn size(v: std.json.Value) u64 {
    return switch (v) {
        .array => |a| a.items.len,
        .object => |o| o.count(),
        else => 1,
    };
}

fn whole(gpa: Allocator, text: []const u8, turns: usize, key: []const u8) !u64 {
    var room: std.heap.ArenaAllocator = .init(gpa);
    defer room.deinit();
    var sum: u64 = 0;
    for (0..turns) |_| {
        _ = room.reset(.retain_capacity);
        const v = try std.json.parseFromSliceLeaky(std.json.Value, room.allocator(), text, .{});
        sum += size(v) + if (v.object.get(key)) |inner| size(inner) else 0;
    }
    return sum;
}

pub fn main(init: std.process.Init) !void {
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    const io = init.io;
    const gpa = init.gpa;
    const Part = enum { json_twitter, json_citm, json_canada, json_typed, json_write };
    const what = std.meta.stringToEnum(Part, args[1]) orelse return;
    var room: [1000]u8 = undefined;
    const name = switch (what) {
        .json_citm => "citm_catalog.json",
        .json_canada => "canada.json",
        else => "twitter.json",
    };
    const path = try std.fmt.bufPrint(&room, "{s}/../sources/simdjson-data/jsonexamples/{s}", .{ args[2], name });
    const text = try std.Io.Dir.cwd().readFileAlloc(io, path, gpa, .unlimited);
    var from = std.Io.Clock.awake.now(io);
    const sum = switch (what) {
        .json_twitter => try whole(gpa, text, 50, "statuses"),
        .json_citm => try whole(gpa, text, 20, "events"),
        .json_canada => try whole(gpa, text, 10, "features"),
        .json_typed => typed: {
            var arena: std.heap.ArenaAllocator = .init(gpa);
            var sum: u64 = 0;
            for (0..50) |_| {
                _ = arena.reset(.retain_capacity);
                const t = try std.json.parseFromSliceLeaky(Timeline, arena.allocator(), text, .{ .ignore_unknown_fields = true });
                for (t.statuses) |s| sum += s.user.followers_count + s.retweet_count + s.user.screen_name.len + s.text.len;
            }
            break :typed sum;
        },
        .json_write => write: {
            const v = try std.json.parseFromSliceLeaky(std.json.Value, init.arena.allocator(), text, .{});
            from = std.Io.Clock.awake.now(io);
            var sum: u64 = 0;
            for (0..50) |_| {
                const out = try std.json.Stringify.valueAlloc(gpa, v, .{});
                defer gpa.free(out);
                sum += @intFromBool(out.len > 400000);
            }
            break :write sum;
        },
    };
    const nanos: f64 = @floatFromInt(from.durationTo(std.Io.Clock.awake.now(io)).nanoseconds);
    var out: [256]u8 = undefined;
    var file: std.Io.File.Writer = .init(.stdout(), io, &out);
    try file.interface.print("{s} {d:.3} ms\n", .{ args[1], nanos / 1e6 });
    try file.interface.flush();
    std.debug.print("{}\n", .{sum});
}
