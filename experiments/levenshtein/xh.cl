// Enumerate straight-line programs over two inputs and up to four temporaries.
// Each instruction picks an ordered pair of available registers and an opcode.
inline ulong eval_op(uint op, ulong a, ulong b) {
    switch (op) {
        case 0: return a & b;
        case 1: return a | b;
        case 2: return a ^ b;
        case 3: return ~a & b;
        case 4: return a + b;
        default: return a - b;
    }
}

__kernel void screen_xh(__global uint *hits, uint count, uint capacity) {
    uint id = get_global_id(0), code = id;
    uint x[4], y[4], op[4];
    uint used = 0;
    for (uint i = 0; i < count; ++i) {
        uint n = i + 2;
        op[i] = code % 6; code /= 6;
        x[i] = code % n; code /= n;
        y[i] = code % n; code /= n;
        if (op[i] != 3 && op[i] != 5 && x[i] > y[i]) return;
        used |= (1u << x[i]) | (1u << y[i]);
    }
    // Shorter programs are screened separately.
    if ((used >> 2) != (1u << (count-1)) - 1u) return;
    for (uint j = 0; j < 256; ++j) {
        // Permute all 4-bit pairs to reject bad candidates early. The low
        // four output bits are independent of every higher input bit.
        uint k = (j * 73 + 91) & 255;
        ulong e = k & 15, p = k >> 4;
        ulong r[6] = {e,p};
        for (uint i = 0; i < count; ++i)
            r[i+2] = eval_op(op[i], r[x[i]], r[y[i]]);
        ulong target = (((e & p) + p) ^ p) | e;
        if ((r[count+1] ^ target) & 15) return;
    }
    // Slot zero counts every match, even if the host must reject overflow.
    uint slot = atomic_inc(hits);
    if (slot < capacity) hits[slot + 1] = id;
}
