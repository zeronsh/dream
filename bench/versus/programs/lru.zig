const std = @import("std");
const common = @import("common.zig");

const Cache = struct {
    const Entry = struct { key: u64, value: u64, node: std.DoublyLinkedList.Node = .{} };

    entries: std.ArrayList(Entry),
    places: std.AutoArrayHashMapUnmanaged(u64, *Entry),
    order: std.DoublyLinkedList = .{},

    fn init(gpa: std.mem.Allocator, capacity: u32) !Cache {
        var places: std.AutoArrayHashMapUnmanaged(u64, *Entry) = .empty;
        try places.ensureTotalCapacity(gpa, capacity);
        return .{ .entries = try .initCapacity(gpa, capacity), .places = places };
    }

    fn touch(cache: *Cache, entry: *Entry) void {
        if (cache.order.first == &entry.node) return;
        cache.order.remove(&entry.node);
        cache.order.prepend(&entry.node);
    }

    fn get(cache: *Cache, key: u64) ?u64 {
        const entry = cache.places.get(key) orelse return null;
        cache.touch(entry);
        return entry.value;
    }

    fn put(cache: *Cache, key: u64, value: u64) void {
        if (cache.places.get(key)) |entry| {
            entry.value = value;
            return cache.touch(entry);
        }
        const entry = if (cache.entries.items.len == cache.entries.capacity) old: {
            const last: *Entry = @fieldParentPtr("node", cache.order.pop().?);
            _ = cache.places.swapRemove(last.key);
            break :old last;
        } else cache.entries.addOneAssumeCapacity();
        entry.* = .{ .key = key, .value = value };
        cache.places.putAssumeCapacity(key, entry);
        cache.order.prepend(&entry.node);
    }
};

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 5000000);
    var cache: Cache = try .init(run.gpa, 20000);
    var dice: common.Dice = .{ .state = 3 };
    var hits: u64 = 0;
    var sum: u64 = 0;
    for (0..run.size) |i| {
        const wide = dice.roll(100000);
        const key = wide * wide / 100000;
        if (cache.get(key)) |v| {
            hits += 1;
            sum +%= v;
        } else cache.put(key, i);
    }
    try run.out.print("{} {}\n", .{ hits, sum });
    try run.out.flush();
}
