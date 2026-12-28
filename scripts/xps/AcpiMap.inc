extern uint64_t atMadt(uint64_t) __asm__("fk_1_atMadt");

static void atPut(uint8_t *p, uint64_t v, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        p[i] = (uint8_t)v;
        v >>= 8;
    }
}
static void atFix(uint8_t *p, size_t n, size_t slot) {
    uint8_t sum = 0;
    for (size_t i = 0; i < n; ++i) sum += p[i];
    p[slot] -= sum;
}
static void atHeader(uint8_t *p, uint32_t sig, size_t n, uint8_t rev) {
    atPut(p, sig, 4);
    atPut(p + 4, n, 4);
    p[8] = rev;
    atFix(p, n, 9);
}
static int testAcpiMap(void) {
    uint8_t r[40] = {0}, x[53] = {0}, m[52] = {0};
    static uint8_t o[1048577];
    uint64_t rp = (uint64_t)(uintptr_t)r, mp = (uint64_t)(uintptr_t)m;
    uint64_t xp = (uint64_t)(uintptr_t)x, op = (uint64_t)(uintptr_t)o;
    atHeader(o, 0x54445353, sizeof o, 2);
    atPut(m + 36, 0xfee00000, 4);
    m[40] = 1;
    m[45] = 8;
    m[48] = 1;
    atHeader(m, 0x43495041, 52, 5);
    atPut(x + 36, op, 8);
    atPut(x + 44, mp, 8);
    atHeader(x, 0x54445358, 52, 1);
    atPut(r, UINT64_C(0x2052545020445352), 8);
    r[15] = 2;
    atPut(r + 20, 36, 4);
    atPut(r + 24, xp, 8);
    atFix(r, 20, 8);
    atFix(r, 36, 32);
    if (atMadt(rp) != mp) return __LINE__;
    if (atMadt(0) || atMadt(UINT64_MAX - 8)) return __LINE__;
    r[8]++;
    atFix(r, 36, 32);
    if (atMadt(rp)) return __LINE__;
    atFix(r, 20, 8);
    if (atMadt(rp)) return __LINE__;
    r[15] = 1;
    atFix(r, 20, 8);
    atFix(r, 36, 32);
    if (atMadt(rp)) return __LINE__;
    r[15] = 3;
    r[20] = 40;
    r[39] = 7;
    atFix(r, 20, 8);
    atFix(r, 40, 32);
    if (atMadt(rp) != mp) return __LINE__;
    r[39]++;
    if (atMadt(rp)) return __LINE__;
    r[39]--;
    atPut(r + 24, UINT64_MAX, 8);
    atFix(r, 40, 32);
    if (atMadt(rp)) return __LINE__;
    atPut(r + 24, xp, 8);
    atFix(r, 40, 32);
    x[9]++;
    if (atMadt(rp)) return __LINE__;
    atHeader(x, 0x54445358, 53, 1);
    if (atMadt(rp)) return __LINE__;
    atHeader(x, 0x54445358, 44, 1);
    if (atMadt(rp)) return __LINE__;
    atPut(x + 36, mp, 8);
    atHeader(x, 0x54445358, 52, 1);
    if (atMadt(rp)) return __LINE__;
    atPut(x + 44, 0, 8);
    atFix(x, 52, 9);
    if (atMadt(rp)) return __LINE__;
    atPut(x + 44, UINT64_MAX - 2, 8);
    atFix(x, 52, 9);
    if (atMadt(rp)) return __LINE__;
    atPut(x + 44, op, 8);
    atFix(x, 52, 9);
    m[51]++;
    if (atMadt(rp)) return __LINE__;
    atHeader(m, 0x43495041, 43, 5);
    if (atMadt(rp)) return __LINE__;
    atHeader(m, 0x43495041, 44, 5);
    if (atMadt(rp) != mp) return __LINE__;
    atHeader(m, 0x54445353, 44, 2);
    atHeader(o, 0x43495041, sizeof o, 5);
    if (atMadt(rp)) return __LINE__;
    atHeader(o, 0x43495041, sizeof o - 1, 5);
    if (atMadt(rp) != op) return __LINE__;
    return 0;
}
