const std = @import("std");
const common = @import("common.zig");

const Edge = struct { to: u32, cost: u32 };
const Step = struct { distance: u64, node: u32 };

fn earlier(_: void, a: Step, b: Step) std.math.Order {
    const first = std.math.order(a.distance, b.distance);
    return if (first == .eq) std.math.order(a.node, b.node) else first;
}

const Graph = struct {
    first: std.ArrayList(u32) = .empty,
    edges: std.ArrayList(Edge) = .empty,

    fn random(gpa: std.mem.Allocator, nodes: usize, degree: usize) !Graph {
        var dice: common.Dice = .{ .state = 17 };
        var g: Graph = .{};
        try g.first.ensureTotalCapacity(gpa, nodes + 1);
        try g.edges.ensureTotalCapacity(gpa, nodes * degree);
        for (0..nodes) |node| {
            g.first.appendAssumeCapacity(@intCast(g.edges.items.len));
            for (0..degree) |k| {
                const state = dice.next();
                const to = if (k == 0) (node + 1) % nodes else (state >> 33) % nodes;
                g.edges.appendAssumeCapacity(.{ .to = @intCast(to), .cost = @as(u32, @truncate(state >> 20)) % 1000 + 1 });
            }
        }
        g.first.appendAssumeCapacity(@intCast(g.edges.items.len));
        return g;
    }

    fn distances(g: *const Graph, gpa: std.mem.Allocator, start: u32) ![]u64 {
        const best = try gpa.alloc(u64, g.first.items.len - 1);
        @memset(best, std.math.maxInt(u64));
        var todo: std.PriorityQueue(Step, void, earlier) = .empty;
        defer todo.deinit(gpa);
        best[start] = 0;
        try todo.push(gpa, .{ .distance = 0, .node = start });
        while (todo.pop()) |step| {
            if (step.distance > best[step.node]) continue;
            for (g.edges.items[g.first.items[step.node]..g.first.items[step.node + 1]]) |edge| {
                const through = step.distance + edge.cost;
                if (through < best[edge.to]) {
                    best[edge.to] = through;
                    try todo.push(gpa, .{ .distance = through, .node = edge.to });
                }
            }
        }
        return best;
    }
};

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 200000);
    const g: Graph = try .random(run.gpa, run.size, 6);
    var sum: u64 = 0;
    var furthest: u64 = 0;
    for (0..3) |start| {
        const found = try g.distances(run.gpa, @intCast(start));
        defer run.gpa.free(found);
        for (found) |d| {
            sum += d;
            furthest = @max(furthest, d);
        }
    }
    try run.out.print("{} {}\n", .{ sum, furthest });
    try run.out.flush();
}
