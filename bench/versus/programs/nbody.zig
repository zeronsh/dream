const std = @import("std");
const common = @import("common.zig");

const solar_mass = 4.0 * std.math.pi * std.math.pi;
const days = 365.24;
const Vec = @Vector(3, f64);

const Body = struct {
    at: Vec,
    speed: Vec,
    mass: f64,

    fn planet(at: Vec, speed: Vec, mass: f64) Body {
        return .{ .at = at, .speed = speed * @as(Vec, @splat(days)), .mass = mass * solar_mass };
    }
};

fn dot(a: Vec, b: Vec) f64 {
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

fn advance(bodies: *[5]Body, dt: f64) void {
    for (bodies, 0..) |*b, i| {
        for (bodies[i + 1 ..]) |*c| {
            const d = b.at - c.at;
            const far = dot(d, d);
            const mag = dt / (far * @sqrt(far));
            b.speed -= d * @as(Vec, @splat(c.mass * mag));
            c.speed += d * @as(Vec, @splat(b.mass * mag));
        }
    }
    for (bodies) |*b| b.at += @as(Vec, @splat(dt)) * b.speed;
}

fn energy(bodies: *const [5]Body) f64 {
    var e: f64 = 0;
    for (bodies, 0..) |b, i| {
        e += 0.5 * b.mass * dot(b.speed, b.speed);
        for (bodies[i + 1 ..]) |c| {
            const d = b.at - c.at;
            e -= b.mass * c.mass / @sqrt(dot(d, d));
        }
    }
    return e;
}

pub fn main(init: std.process.Init) !void {
    var run: common.Run = undefined;
    try run.start(init, 5000000);
    var bodies = [5]Body{
        .{ .at = @splat(0), .speed = @splat(0), .mass = solar_mass },
        .planet(.{ 4.84143144246472090, -1.16032004402742839, -0.103622044471123109 }, .{ 0.00166007664274403694, 0.00769901118419740425, -0.0000690460016972063023 }, 0.000954791938424326609),
        .planet(.{ 8.34336671824457987, 4.12479856412430479, -0.403523417114321381 }, .{ -0.00276742510726411831, 0.00499852801234917238, 0.0000230417297573763929 }, 0.000285885980666130812),
        .planet(.{ 12.8943695621391310, -15.1111514016986312, -0.223307578892655734 }, .{ 0.00296460137564761618, 0.00237847173959480950, -0.0000296589568540237556 }, 0.0000436624404335156298),
        .planet(.{ 15.3796971148509165, -25.9193146099879641, 0.179258772950371181 }, .{ 0.00268067772490389322, 0.00162824170038242295, -0.0000951592254519715870 }, 0.0000515138902046611451),
    };
    var p: Vec = @splat(0);
    for (bodies) |b| p += b.speed * @as(Vec, @splat(b.mass));
    bodies[0].speed = -p / @as(Vec, @splat(solar_mass));
    try run.out.print("{d:.9}\n", .{energy(&bodies)});
    for (0..run.size) |_| advance(&bodies, 0.01);
    try run.out.print("{d:.9}\n", .{energy(&bodies)});
    try run.out.flush();
}
