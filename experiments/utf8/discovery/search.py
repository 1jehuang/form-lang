# /// script
# dependencies = ["numpy", "pyopencl"]
# ///
"""Enumerate independent AVX2 byte transforms + one merge for UTF-8 carry."""
from collections import Counter
import numpy as np
import pyopencl as cl

OPS = 'and or xor andnot add sub subusb addusb minub maxub minsb maxsb eq gtsb avgub addsb subsb signb'.split()
SOURCE = r'''
uchar gate(uint op, uchar a, uchar b) {
    char x = as_char(a), y = as_char(b);
    switch(op) {
    case 0: return a & b;
    case 1: return a | b;
    case 2: return a ^ b;
    case 3: return ~a & b;
    case 4: return a + b;
    case 5: return a - b;
    case 6: return sub_sat(a,b);
    case 7: return add_sat(a,b);
    case 8: return min(a,b);
    case 9: return max(a,b);
    case 10: return min(x,y);
    case 11: return max(x,y);
    case 12: return -(a == b);
    case 13: return -(x > y);
    case 14: return rhadd(a,b);
    case 15: return add_sat(x,y);
    case 16: return sub_sat(x,y);
    default: return y == 0 ? 0 : y < 0 ? -x : x;
    }
}
uchar run(uint i, uint j, uint k, uchar q, uchar r) {
    return gate(k, gate(i>>8,q,i), gate(j>>8,r,j));
}
// Filter using boundary points. A bit survives iff it implements carry.
__kernel void filter_pairs(__global uint *out, uint n, uint k) {
    uint id=get_global_id(0), i=id%n, j=id/n;
    uchar valid=run(i,j,k,224,239) & run(i,j,k,223,240) & ~run(i,j,k,223,239);
    if (!valid) return;
    valid &= run(i,j,k,255,0) & run(i,j,k,0,255) & ~run(i,j,k,0,0);
    if (!valid) return;
    for(uint a=0;a<256 && valid;a++) {
        valid &= run(i,j,k,a,0) ^ -(a<224);
        valid &= run(i,j,k,0,a) ^ -(a<240);
    }
    if (valid) out[1+atomic_inc(out)]=id;
}
__kernel void verify_pairs(__global uint *ids, uint n, uint k, __global uint *result) {
    uint idx=get_global_id(0), id=ids[idx+1], i=id%n, j=id/n;
    uchar valid=255, used=0;
    for(uint q=0;q<256 && valid;q++) for(uint r=0;r<256;r++) {
        uchar value=run(i,j,k,q,r);
        used |= value;
        valid &= value ^ -(q<224 && r<240);
    }
    result[idx]=valid | ((uint)used<<8);
}
'''


def main():
    dev = next(d for p in cl.get_platforms() for d in p.get_devices(cl.device_type.GPU))
    ctx = cl.Context([dev])
    queue = cl.CommandQueue(ctx)
    program = cl.Program(ctx, SOURCE).build()
    screen, verify = program.filter_pairs, program.verify_pairs
    n = np.uint32(len(OPS)*256)
    size = int(n)**2
    print(dev.name, size*len(OPS), 'programs')
    ids = cl.Buffer(ctx, cl.mem_flags.READ_WRITE, 4*(size+1))
    found = []
    for k, name in enumerate(OPS):
        cl.enqueue_fill_buffer(queue, ids, np.uint32(0), 0, 4)
        screen(queue, (size,), None, ids, n, np.uint32(k))
        count = np.empty(1, np.uint32)
        cl.enqueue_copy(queue, count, ids)
        if not count[0]:
            continue
        programs = np.empty(int(count[0])+1, np.uint32)
        cl.enqueue_copy(queue, programs, ids)
        results = np.empty(int(count[0]), np.uint32)
        buf = cl.Buffer(ctx, cl.mem_flags.WRITE_ONLY, results.nbytes)
        verify(queue, results.shape, None, ids, n, np.uint32(k), buf)
        cl.enqueue_copy(queue, results, buf)
        for idx, result in zip(programs[1:], results):
            used, bit = divmod(int(result), 256)
            if bit:
                j, i = divmod(int(idx), int(n))
                exact = used == bit and bit.bit_count() == 1
                found.append((not exact, name, OPS[i>>8], i%256, OPS[j>>8], j%256, bit))
    print('exact:', sum(not t[0] for t in found), 'including masked:', len(found))
    print('merge counts:', sorted(Counter(t[1] for t in found).items()))
    print('needsMask merge qOp qConst rOp rConst validBits')
    for t in sorted(found):
        print(*t)


if __name__ == '__main__':
    main()
