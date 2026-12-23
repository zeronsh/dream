const std = @import("std");
const httpz = @import("httpz");

fn hello(_: *httpz.Request, res: *httpz.Response) !void {
    res.content_type = .TEXT;
    res.body = "Hello, World!";
}

pub fn main(init: std.process.Init) !void {
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    const cores = try std.fmt.parseInt(u16, args[2], 10);
    var server = try httpz.Server(void).init(init.io, init.gpa, .{
        .address = .localhost(try std.fmt.parseInt(u16, args[1], 10)),
        .workers = .{ .count = cores },
        .thread_pool = .{ .count = cores },
    }, {});
    defer server.deinit();
    var router = try server.router(.{});
    router.get("/plaintext", hello, .{});
    try server.listen();
}
