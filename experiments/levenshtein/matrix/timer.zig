const distance = @import("levenshtein.zig").levenshteinDistance(u32);
const std = @import("std");
pub fn main() !void {
    const alloc = std.heap.c_allocator;
    const args = try std.process.argsAlloc(alloc);
    defer std.process.argsFree(alloc, args);
    const words = args[1..];
    for (0..4) |_| {
        var timer = try std.time.Timer.start();
        const out = try alloc.alloc(u32, words.len*(words.len-1)/2);
        defer alloc.free(out);
        var n: usize = 0;
        for (words, 0..) |a,i| {
            for (words[i+1..]) |b| {
                const x: []const u8 = a;
                const y: []const u8 = b;
                out[n] = distance(alloc,&x,&y);
                n += 1;
            }
        }
        const elapsed: f64 = @floatFromInt(timer.read());
        var sum: u64 = 0;
        for (out) |d| sum += d;
        try std.io.getStdOut().writer().print("{d} {d}\n",.{elapsed/1e6,sum});
    }
}
