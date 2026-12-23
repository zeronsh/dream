const std = @import("std");
const common = @import("common.zig");

const none = std.math.maxInt(u32);
const Node = struct { left: u32, right: u32 };
const Nodes = std.ArrayList(Node);

fn build(gpa: std.mem.Allocator, nodes: *Nodes, depth: u32) !u32 {
    var node: Node = .{ .left = none, .right = none };
    if (depth > 0) {
        node.left = try build(gpa, nodes, depth - 1);
        node.right = try build(gpa, nodes, depth - 1);
    }
    try nodes.append(gpa, node);
    return @intCast(nodes.items.len - 1);
}

fn count(nodes: []const Node, at: u32) u32 {
    const n = nodes[at];
    return if (n.left == none) 1 else 1 + count(nodes, n.left) + count(nodes, n.right);
}

fn tree(gpa: std.mem.Allocator, depth: u32) !u32 {
    var nodes: Nodes = .empty;
    defer nodes.deinit(gpa);
    const root = try build(gpa, &nodes, depth);
    return count(nodes.items, root);
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 18);
    const deepest: u32 = @intCast(run.size);
    try run.out.print("stretch tree of depth {}: {}\n", .{ deepest + 1, try tree(run.gpa, deepest + 1) });
    var long: Nodes = .empty;
    defer long.deinit(run.gpa);
    const root = try build(run.gpa, &long, deepest);
    var depth: u32 = 4;
    while (depth <= deepest) : (depth += 2) {
        const rounds = @as(u32, 1) << @intCast(deepest - depth + 4);
        var total: u32 = 0;
        for (0..rounds) |_| total += try tree(run.gpa, depth);
        try run.out.print("{} trees of depth {}: {}\n", .{ rounds, depth, total });
    }
    try run.out.print("long lived tree of depth {}: {}\n", .{ deepest, count(long.items, root) });
    try run.out.flush();
}
