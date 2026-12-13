// Rows of the truth table are packed in ascending a + 2*b + 4*c order.
__constant uchar inputs[5] = {0xaa, 0xcc, 0xf0, 0xff, 0};

static inline uchar gate(uint op, uchar x, uchar y) {
    switch (op) {
        case 0: return x & y;
        case 1: return x | y;
        case 2: return x ^ y;
        case 3: return ~x & y;
        default: return ~y & x;
    }
}

__kernel void screen(__global uchar *hits) {
    uint id = get_global_id(0);
    uint first = id / 625, second = id / 25 % 25, third = id % 25;
    uint x = first / 20, y = first / 4 % 5, op = first % 4;
    uchar t = gate(op, inputs[x], inputs[y]);
    t = gate(second % 5, t, inputs[second / 5]);
    t = gate(third % 5, t, inputs[third / 5]);
    // Canonical first operand order for commutative gates only.
    hits[id] = (op == 3 || x <= y) && t == 0xf1;
}
