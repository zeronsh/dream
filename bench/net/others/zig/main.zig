const std = @import("std");
const httpz = @import("httpz");

const blocks = [3][]const u8{ &@as([1024]u8, @splat('x')), &@as([65536]u8, @splat('x')), &@as([1048576]u8, @splat('x')) };

pub fn main(init: std.process.Init) !void {
    var args = try init.minimal.args.iterateAllocator(init.gpa);
    _ = args.next();
    const port = try std.fmt.parseInt(u16, args.next().?, 10);
    var server = try httpz.Server(void).init(init.io, std.heap.smp_allocator, .{
        .address = .localhost(port),
        .workers = .{ .count = 1, .max_conn = 8192 },
        .thread_pool = .{ .count = 1 },
        .request = .{ .max_body_size = 1 << 26 },
    }, {});
    var router = try server.router(.{});
    router.get("/plaintext", plaintext, .{});
    router.get("/json", json, .{});
    router.get("/bytes/:size", bytes, .{});
    router.post("/upload", upload, .{});
    try server.listen();
}

fn plaintext(_: *httpz.Request, res: *httpz.Response) !void {
    res.content_type = .TEXT;
    res.body = "Hello, World!";
}

fn json(_: *httpz.Request, res: *httpz.Response) !void {
    try res.json(.{ .message = "Hello, World!" }, .{});
}

fn bytes(req: *httpz.Request, res: *httpz.Response) !void {
    const size = try std.fmt.parseInt(usize, req.param("size").?, 10);
    res.content_type = .BINARY;
    res.body = blocks[if (size == 1024) 0 else if (size == 65536) 1 else 2];
}

fn upload(req: *httpz.Request, res: *httpz.Response) !void {
    const size = if (req.body()) |body| body.len else 0;
    res.content_type = .TEXT;
    res.body = try std.fmt.allocPrint(res.arena, "{d}", .{size});
}
