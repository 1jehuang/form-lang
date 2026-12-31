// Test-only differential kernel. One page of deterministic source bytes.
// First 4096 cases exercise every aligned length. Then vary all 8x8 source
// and output residues against tails and each frame/error condition.
kernel void check_frames(global const uchar *src, global uchar *storage, global uint *errors) {
    uint id = get_global_id(0), k = id - 4096;
    global uchar *a = storage + id * (2 * (4160 + TRACE_CAP));
    global uchar *b = a + 4160 + TRACE_CAP;
    uint off = 0, count = id + 1, cap = 4096;
    VM s = {0};
    s.stage = 3;
    s.tag = 1;
    s.left = count;
    if (id >= 4096) {
        off = k & 7;
        s.written = (k >> 3) & 7;
        count = 1 + ((k >> 6) & 31);
        if (count > 24) count += 4056;
        s.left = count;
        switch (k >> 11) {
        case 0: break;
        case 1: s.left++; break;
        case 2: s.left = max(1u, count - 1); break;
        case 3: cap = s.written + count; break;
        case 4: cap = s.written + count - 1; break;
        case 5: s.exit_seen = 1; break;
        case 6: s.tag = 3; break;
        case 7: s.tag = 4; s.left = 1; break;
        }
    }
    VM t = s;
    output_chunk(&s, src, off, count, a, cap, a + 4160);
    for (uint i = 0; i < count && !t.error; ++i)
        output_byte(&t, b, cap, b + 4160, src[off + i]);
    uint bad = (s.error != t.error || s.exit_seen != t.exit_seen || s.status != t.status ||
                s.stage != t.stage || s.tag != t.tag || s.left != t.left || s.trace != t.trace ||
                s.written != t.written);
    for (uint i = 0; i < 4160 + TRACE_CAP; ++i)
        bad |= a[i] ^ b[i];
    errors[id] = bad;
}
