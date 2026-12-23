const std = @import("std");
const common = @import("common.zig");

const Position = struct { x: f64, y: f64 };
const Address = struct { street: []const u8, number: u32, position: Position };
const Account = struct {
    id: u64,
    name: []const u8,
    email: []const u8,
    active: bool,
    balance: f64,
    tags: []const []const u8,
    home: Address,
};

const names = [_][]const u8{ "Ada", "Grace", "Edsger", "Barbara", "Donald", "Tony", "Leslie", "Frances" };
const kinds = [_][]const u8{ "admin", "staff", "beta", "partner", "trial", "archived \"old\"" };

fn accounts(arena: std.mem.Allocator, count: usize) ![]Account {
    var dice: common.Dice = .{ .state = 11 };
    const list = try arena.alloc(Account, count);
    for (list, 0..) |*a, id| {
        const name = names[dice.roll(8)];
        const tags = try arena.alloc([]const u8, dice.roll(4));
        for (tags) |*t| t.* = kinds[dice.roll(6)];
        const balance = @as(f64, @floatFromInt(dice.roll(1000000))) / 100.0;
        const number: u32 = @intCast(dice.roll(300));
        const x = @as(f64, @floatFromInt(dice.roll(36000))) / 100.0 - 180.0;
        const y = @as(f64, @floatFromInt(dice.roll(18000))) / 100.0 - 90.0;
        a.* = .{
            .id = id,
            .name = name,
            .email = try std.fmt.allocPrint(arena, "{s}{}@example.com", .{ name, id }),
            .active = dice.roll(2) == 1,
            .balance = balance,
            .tags = tags,
            .home = .{ .street = "Main Street", .number = number, .position = .{ .x = x, .y = y } },
        };
    }
    return list;
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 100000);
    const text = made: {
        var arena: std.heap.ArenaAllocator = .init(run.gpa);
        defer arena.deinit();
        break :made try std.json.Stringify.valueAlloc(run.gpa, try accounts(arena.allocator(), run.size), .{});
    };
    defer run.gpa.free(text);
    var total: f64 = 0;
    var tags: usize = 0;
    var east: usize = 0;
    var length: usize = 0;
    for (0..4) |_| {
        const parsed = try std.json.parseFromSlice([]Account, run.gpa, text, .{});
        defer parsed.deinit();
        for (parsed.value) |a| {
            if (a.active) total += a.balance;
            tags += a.tags.len;
            if (a.home.position.x > 0) east += 1;
        }
        const again = try std.json.Stringify.valueAlloc(run.gpa, parsed.value, .{});
        defer run.gpa.free(again);
        length += again.len;
    }
    try run.out.print("{} {d:.2} {} {}\n", .{ length, total, tags, east });
    try run.out.flush();
}
