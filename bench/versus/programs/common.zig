const std = @import("std");

pub const Run = struct {
    gpa: std.mem.Allocator,
    size: usize,
    buffer: [4096]u8 = undefined,
    file: std.Io.File.Writer = undefined,
    out: *std.Io.Writer = undefined,

    pub fn start(run: *Run, init: std.process.Init, usual: usize) !void {
        const args = try init.minimal.args.toSlice(init.arena.allocator());
        run.gpa = init.gpa;
        run.size = if (args.len > 1) try std.fmt.parseInt(usize, args[1], 10) else usual;
        run.file = .init(.stdout(), init.io, &run.buffer);
        run.out = &run.file.interface;
    }
};

pub const Dice = struct {
    state: u64,

    pub fn next(dice: *Dice) u64 {
        dice.state = dice.state *% 6364136223846793005 +% 1442695040888963407;
        return dice.state;
    }

    pub fn roll(dice: *Dice, sides: u64) u64 {
        return (dice.next() >> 33) % sides;
    }
};
