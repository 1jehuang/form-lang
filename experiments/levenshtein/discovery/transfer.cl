// Six rows fit in a byte. A work item tests three instructions. The fourth
// is synthesized by checking only the still-missing output, not all programs.
inline uint apply(uint op, uint a, uint b) {
    return op == 0 ? a & b : op == 1 ? a | b : op == 2 ? a ^ b : ~a & b;
}

// Dense: all ordered operands. Compact: unordered distinct operands, with
// both orders for ANDNOT. Same-source gates yield a copy or zero. Zero
// cannot help because ones is free and an output is never constant.
inline uint step(uint digit, uint n, uint *r) {
#if COMPACT
    uint op = digit % 5, pair = digit / 5;
    uint j = 1 + (pair >= 1) + (pair >= 3) + (pair >= 6) + (pair >= 10);
    uint i = pair - j*(j-1)/2;
    return op == 4 ? ~r[j] & r[i] : apply(op, r[i], r[j]);
#else
    return apply(digit % 4, r[digit/4 % n], r[digit/4/n]);
#endif
}

inline uint last(uint a, uint b, uint y) {
    if ((a & b) == y) return 0;
    if ((a | b) == y) return 1;
    if ((a ^ b) == y) return 2;
    if ((~a & b) == y) return 3;
    if ((~b & a) == y) return 4;
    return 5;
}

#if COMPACT
#define N1 30
#define N2 50
#else
#define N1 64
#define N2 100
#endif

__kernel void synth(__global const uchar4 *tables, __global uint *best) {
    uint task = get_global_id(1), id = get_global_id(0);
    uchar4 tab = tables[task];
    uint r[7] = {tab.x, tab.y, 42, 63};
    r[4] = step(id % N1, 4, r);
    r[5] = step(id / N1 % N2, 5, r);
    r[6] = step(id / (N1*N2), 6, r);
    uint p = tab.z, q = tab.w;
    uint a = r[4]==p ? 1 : r[5]==p ? 2 : r[6]==p ? 3 : 0;
    uint b = r[4]==q ? 1 : r[5]==q ? 2 : r[6]==q ? 3 : 0;
    if (a && b) {
        atomic_min(best+task, (max(a,b)<<29) | id);
    } else if (a || b) {
        uint y = a ? q : p;
        for (uint j=1; j<7; ++j) for (uint i=0; i<j; ++i) {
            uint op = last(r[i],r[j],y);
            if (op < 5) {
                atomic_min(best+task, (4u<<29) | (((j*7+i)*5+op)<<20) | id);
                return;
            }
        }
    }
}
