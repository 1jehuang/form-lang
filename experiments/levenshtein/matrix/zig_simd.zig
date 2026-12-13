// vectors.cpp supplies four consecutive u64s per mask, aligned to 8, not 32.
const Lanes = [4]u64;
const Delta = extern struct { pos: Lanes, neg: Lanes };
const V = @Vector(4, u64);

// Run four 64-column Myers blocks in parallel. The carry at each byte is
// the horizontal difference at the left boundary, overwritten with the
// difference at the right boundary for the next block.
export fn zig_sweep(
    noalias text: [*]const u8,
    len: usize,
    noalias profile: *const [256]Lanes,
    noalias carry: [*]Delta,
    noalias out: *Delta,
) void {
    var pos: V = @splat(~@as(u64, 0));
    var neg: V = @splat(0);
    for (text[0..len], carry[0..len]) |byte, *edge| {
        const eq: V = profile[byte];
        const pin: V = edge.pos;
        const nin: V = edge.neg;
        const vertical = eq | neg;
        const match = eq | nin;
        const sum = pos +% (pos & match);
        // Split Xh = (sum ^ pos) | match on the bits of pos. Where pos
        // is set the XOR complements sum, elsewhere it leaves sum intact.
        const mh = pos & (~sum | match);
        const ph = neg | ~(pos | match | sum);
        edge.* = .{ .pos = ph >> @splat(63), .neg = mh >> @splat(63) };

        const p = (ph << @splat(1)) | pin;
        const m = (mh << @splat(1)) | nin;
        pos = m | ~(vertical | p);
        neg = vertical & p;
    }
    out.* = .{ .pos = pos, .neg = neg };
}
