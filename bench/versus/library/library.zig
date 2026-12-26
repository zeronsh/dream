const std = @import("std");
const Allocator = std.mem.Allocator;

const Dice = struct {
    state: u64,

    fn next(dice: *Dice) u64 {
        dice.state = dice.state *% 6364136223846793005 +% 1442695040888963407;
        return dice.state;
    }

    fn roll(dice: *Dice, sides: u64) u64 {
        return (dice.next() >> 33) % sides;
    }
};

const Part = enum {
    lines, count_words, find, utf8, lower, replace, read_ints, write_ints, read_floats, write_floats,
    gunzip, unzstd, gzip, zstd, crc32, sha256, hash, to_base64, from_base64,
    sort_random, sort_nearly, sort_few, sort_floats, sort_strings, sort_records,
    map_insert, map_hit, map_miss, map_shuffled, map_iterate, map_churn, map_words, tree_insert, tree_find, tree_range,
};

var io: std.Io = undefined;
var from: std.Io.Timestamp = undefined;
var folder: []const u8 = undefined;

fn now() std.Io.Timestamp {
    return std.Io.Clock.awake.now(io);
}

fn load(gpa: Allocator, name: []const u8) ![]u8 {
    var room: [1000]u8 = undefined;
    const path = try std.fmt.bufPrint(&room, "{s}/{s}", .{ folder, name });
    return std.Io.Dir.cwd().readFileAlloc(io, path, gpa, .unlimited);
}

fn texts(gpa: Allocator, what: Part) !?u64 {
    const text = try load(gpa, switch (what) {
        .utf8 => "mixed.txt",
        .read_ints, .write_ints => "ints.txt",
        .read_floats, .write_floats => "floats.txt",
        else => "words.txt",
    });
    var sum: u64 = 0;
    from = now();
    var lines = std.mem.splitScalar(u8, std.mem.trimEnd(u8, text, "\n"), '\n');
    switch (what) {
        .lines => while (lines.next()) |line| {
            sum += line.len & 1;
        },
        .count_words => {
            var words = std.mem.tokenizeAny(u8, text, " \n");
            while (words.next()) |word| sum += word.len & 1;
        },
        .find => sum = std.mem.count(u8, text, "quophakaneter"),
        .utf8 => for (0..10) |i| {
            sum += @intFromBool(std.unicode.utf8ValidateSlice(text[i..]));
        },
        .replace => sum = (try std.mem.replaceOwned(u8, gpa, text, "ter", "x")).len,
        .read_ints => while (lines.next()) |line| {
            sum +%= @bitCast(try std.fmt.parseInt(i64, line, 10));
        },
        .read_floats => while (lines.next()) |line| {
            sum ^= @bitCast(try std.fmt.parseFloat(f64, line));
        },
        .write_ints => {
            var all: std.ArrayList(i64) = .empty;
            while (lines.next()) |line| try all.append(gpa, try std.fmt.parseInt(i64, line, 10));
            var out: std.Io.Writer.Allocating = .init(gpa);
            from = now();
            for (all.items) |x| try out.writer.print("{}\n", .{x});
            sum = out.written().len;
        },
        .write_floats => {
            var all: std.ArrayList(f64) = .empty;
            while (lines.next()) |line| try all.append(gpa, try std.fmt.parseFloat(f64, line));
            var out: std.Io.Writer.Allocating = .init(gpa);
            from = now();
            for (all.items) |x| try out.writer.print("{d}\n", .{x});
            sum = @intFromBool(out.written().len > 1000000);
        },
        else => return null,
    }
    return sum;
}

fn codecs(gpa: Allocator, what: Part) !?u64 {
    const bytes = try load(gpa, switch (what) {
        .gunzip => "words.gz",
        .unzstd => "words.zst",
        else => "words.txt",
    });
    from = now();
    switch (what) {
        .gunzip => {
            var in: std.Io.Reader = .fixed(bytes);
            var out: std.Io.Writer.Allocating = .init(gpa);
            var plain: std.compress.flate.Decompress = .init(&in, .gzip, &.{});
            return try plain.reader.streamRemaining(&out.writer);
        },
        .unzstd => {
            var in: std.Io.Reader = .fixed(bytes);
            var out: std.Io.Writer.Allocating = .init(gpa);
            var plain: std.compress.zstd.Decompress = .init(&in, &.{}, .{});
            return try plain.reader.streamRemaining(&out.writer);
        },
        .gzip => {
            var out: std.Io.Writer.Allocating = try .initCapacity(gpa, 1 << 16);
            const room = try gpa.alloc(u8, std.compress.flate.max_window_len);
            var small: std.compress.flate.Compress = try .init(&out.writer, room, .gzip, .level_6);
            try small.writer.writeAll(bytes);
            try small.finish();
            const kilo: f64 = @floatFromInt(out.written().len);
            var line: [64]u8 = undefined;
            var file: std.Io.File.Writer = .init(.stdout(), io, &line);
            try file.interface.print("gzip_size {d:.3} kB\n", .{kilo / 1e3});
            try file.interface.flush();
            return 1;
        },
        .crc32 => {
            var sum: u64 = 0;
            for (0..10) |i| sum = sum *% 31 +% std.hash.Crc32.hash(bytes[i..]);
            return sum;
        },
        .sha256 => {
            var digest: [32]u8 = undefined;
            std.crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
            return digest[0];
        },
        .hash => {
            var sum: u64 = 0;
            for (0..10) |i| sum ^= std.hash.Wyhash.hash(i, bytes[i..]);
            return @intFromBool(sum != 1);
        },
        else => {
            const coder = std.base64.standard;
            const coded = try gpa.alloc(u8, coder.Encoder.calcSize(bytes.len));
            _ = coder.Encoder.encode(coded, bytes);
            if (what == .to_base64) return coded.len;
            from = now();
            const back = try gpa.alloc(u8, try coder.Decoder.calcSizeForSlice(coded));
            try coder.Decoder.decode(back, coded);
            return back.len;
        },
    }
}

const Record = struct { key: u32, place: u32, rest: [3]u64 };

fn before(_: void, a: Record, b: Record) bool {
    return a.key < b.key;
}

fn textBefore(_: void, a: []const u8, b: []const u8) bool {
    return std.mem.order(u8, a, b) == .lt;
}

fn sorts(gpa: Allocator, what: Part) !u64 {
    var dice: Dice = .{ .state = 1 };
    const n = 1000000;
    switch (what) {
        .sort_strings => {
            var words = std.mem.tokenizeAny(u8, try load(gpa, "words.txt"), " \n");
            const all = try gpa.alloc([]const u8, 500000);
            for (all) |*w| w.* = words.next().?;
            from = now();
            std.mem.sortUnstable([]const u8, all, {}, textBefore);
            return all[250000].len;
        },
        .sort_records => {
            const all = try gpa.alloc(Record, n);
            for (all, 0..) |*r, i| r.* = .{ .key = @intCast(dice.roll(100000)), .place = @intCast(i), .rest = @splat(i) };
            from = now();
            std.mem.sort(Record, all, {}, before);
            return all[n / 2].place;
        },
        .sort_floats => {
            const all = try gpa.alloc(f64, n);
            for (all) |*x| x.* = @as(f64, @floatFromInt(dice.next())) / 1e9;
            from = now();
            std.mem.sortUnstable(f64, all, {}, std.sort.asc(f64));
            return @trunc(all[n / 2]);
        },
        else => {
            const all = try gpa.alloc(u64, n);
            for (all, 0..) |*x, i| x.* = switch (what) {
                .sort_random => dice.next(),
                .sort_nearly => if (dice.roll(100) == 0) dice.roll(n) else i,
                else => dice.roll(20),
            };
            from = now();
            std.mem.sortUnstable(u64, all, {}, std.sort.asc(u64));
            return all[n / 2];
        },
    }
}

fn maps(gpa: Allocator, what: Part) !?u64 {
    const n = 1000000;
    var dice: Dice = .{ .state = 1 };
    var sum: u64 = 0;
    if (what == .map_words) {
        var words = std.mem.tokenizeAny(u8, try load(gpa, "words.txt"), " \n");
        from = now();
        var counts: std.StringHashMapUnmanaged(u64) = .empty;
        while (words.next()) |word| {
            const slot = try counts.getOrPut(gpa, word);
            if (!slot.found_existing) slot.value_ptr.* = 0;
            slot.value_ptr.* += 1;
        }
        return counts.count();
    }
    if (what == .map_churn) {
        var map: std.AutoArrayHashMapUnmanaged(u64, u64) = .empty;
        var old: Dice = .{ .state = 1 };
        for (0..100000) |i| try map.put(gpa, dice.next() >> 1, i);
        from = now();
        for (0..3000000) |i| {
            if (map.fetchSwapRemove(old.next() >> 1)) |had| sum +%= had.value;
            try map.put(gpa, dice.next() >> 1, i);
        }
        return sum +% map.count();
    }
    var map: std.AutoHashMapUnmanaged(u64, u64) = .empty;
    for (0..n) |i| try map.put(gpa, dice.next() >> 1, i);
    if (what == .map_insert) return map.count();
    from = now();
    if (what == .map_iterate) {
        for (0..10) |_| {
            var each = map.iterator();
            while (each.next()) |e| sum +%= e.key_ptr.* ^ e.value_ptr.*;
        }
        return sum;
    }
    if (what == .map_shuffled) {
        dice.state = 1;
        const keys = try gpa.alloc(u64, n);
        for (keys) |*k| k.* = dice.next() >> 1;
        const asked = try gpa.alloc(u64, n);
        for (asked, 0..) |*k, i| k.* = keys[i * 611953 % n];
        from = now();
        for (0..2) |_| {
            for (asked) |k| sum +%= map.get(k) orelse 0;
        }
        return sum;
    }
    for (0..2) |_| {
        dice.state = if (what == .map_hit) 1 else 2;
        for (0..n) |_| sum +%= map.get(dice.next() >> 1) orelse 0;
    }
    return sum;
}

pub fn main(init: std.process.Init) !void {
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    io = init.io;
    folder = args[2];
    const what = std.meta.stringToEnum(Part, args[1]).?;
    from = now();
    const name = args[1];
    const found: ?u64 = if (std.mem.startsWith(u8, name, "sort"))
        try sorts(init.gpa, what)
    else if (std.mem.startsWith(u8, name, "map"))
        try maps(init.gpa, what)
    else switch (what) {
        .gunzip, .unzstd, .gzip, .crc32, .sha256, .hash, .to_base64, .from_base64 => try codecs(init.gpa, what),
        .zstd, .lower, .tree_insert, .tree_find, .tree_range => null,
        else => try texts(init.gpa, what),
    };
    const sum = found orelse return;
    const nanos: f64 = @floatFromInt(from.durationTo(now()).nanoseconds);
    var room: [256]u8 = undefined;
    var file: std.Io.File.Writer = .init(.stdout(), io, &room);
    try file.interface.print("{s} {d:.3} ms\n", .{ name, nanos / 1e6 });
    try file.interface.flush();
    std.debug.print("{}\n", .{sum});
}
