// Complete 64-byte blocks only. Callers have translated and charged the
// fragment, excluded overlap and checked both bounds. vload/vstore require
// scalar (not vector) alignment. Keep the original loops for every residue.
static inline uint blocks(global uchar *dst, global const uchar *src,
                          uint n, uint copy, uchar value) {
    if (((size_t)dst | (size_t)src) & 3) return 0;
    uint i = 0;
    if (copy) {
        for (; i + 64 <= n; i += 64) {
            uint16 v = vload16(0, (global const uint *)(src + i));
            vstore16(v, 0, (global uint *)(dst + i));
        }
    } else {
        uint16 v = (uint16)((uint)value * 0x01010101u);
        for (; i + 64 <= n; i += 64) vstore16(v, 0, (global uint *)(dst + i));
    }
    return i;
}

// Only for a fully bounded range in the supervisor's high direct map.
// The base target already charged all words. Never skip a prefix mismatch.
static inline ulong direct_words(global ulong *w, uint n, ulong x, uint fill) {
    uint j = 0;
    if (!fill) {
        for (; j < n; ++j) if (w[j] != x) return j;
        return n;
    }
    for (; j + 8 <= n; j += 8) vstore8((ulong8)x, 0, w + j);
    for (; j < n; ++j) w[j] = x;
    return x;
}

// One fragment per work item, including the leading/trailing red zones.
// Exercise a page's worth of lengths and every source/destination residue.
kernel void check_blocks(global const uchar *src, global uchar *storage, global uint *errors) {
    uint id = get_global_id(0), k = id / 2, copy = id & 1;
    uint from = k < 4097 ? 0 : k % 4, to = k < 4097 ? 0 : (k / 4) % 4;
    uint n = k < 4097 ? k : ((k - 4097) / 16) + 32;
    global uchar *page = storage + 4128 * id;
    uchar fill = (uchar)(k * 73);
    uint used = blocks(page + to, src + from, n, copy, fill);
    uint want = ((from | to) & 3) ? 0 : n & ~63u;
    uint bad = used != want;
    for (uint i = 0; i < 4128; ++i) {
        uchar v = i >= to && i - to < want ? (copy ? src[from + i - to] : fill) : 0xa5;
        bad |= page[i] ^ v;
    }
    errors[id] = bad;
}
