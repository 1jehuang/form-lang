// Inputs encode every valid row of (A = not PH, B = MH, X = XV).
// Search three operations writing M,P and P again. Inputs and M remain
// available at the final gate. Only these scratch-free allocations are used.
inline uint op(uint code, uint *r) {
    uint a = r[(code >> 2) % 6], b = r[code / 24];
    switch (code & 3) {
      case 0: return a & b;
      case 1: return a | b;
      case 2: return a ^ b;
      default: return ~a & b;
    }
}
__kernel void valid(__global uint *results, uint capacity) {
    uint id = get_global_id(0);
    // rows A,B = 00,10,11, with X alternating 0,1
    uint r[6] = {60,48,42,63,0,0};
    uint m = id%144, p = (id/144)%144, q = id/(144*144);
    if ((m>>2)%6 >= 4 || m/24 >= 4 || (p>>2)%6 == 5 || p/24 == 5) return;
    r[4] = op(m,r);
    if (r[4] != 2) return; // X & ~A
    r[5] = op(p,r);
    if ((q>>2)%6 != 5 && q/24 != 5) return;
    if (op(q,r) != 52) return; // (A & ~X) | B
    uint slot = atomic_inc(results);
    if (slot < capacity) results[slot+1] = id;
}
