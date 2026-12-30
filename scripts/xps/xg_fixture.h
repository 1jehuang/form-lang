#ifndef XG_FIXTURE_H
#define XG_FIXTURE_H
/* Guest-only, synthetic. Addresses other than CPU pointers are test words,
 * never dereferenced. s is a private aligned 4 KiB CPU page. Stage with
 * BME off. Before testing active admission simulate mediation + BME. */
static void xgvGrant(uint64_t *s, uintptr_t bar, uintptr_t arena,
                     uint64_t sl, uint64_t epoch) {
    memset(s, 0, 4096);
    s[0] = 0x100;
    s[1] = epoch;
    s[2] = 0x71;
    s[3] = UINT64_C(0xe9de008cee690402);
    s[4] = UINT64_C(0x12c89804f0efda);
    s[5] = sl;
    s[6] = 0x1000000;
    s[7] = arena;
    s[8] = 0x7000;
    s[9] = 0x2000000;
    s[10] = 0x30;
    s[11] = 0x9c200000;
    s[12] = bar;
    s[13] = s[14] = 0x4000;
    s[15] = 0x1ff0000;
    for (unsigned i = 0; i < 7; ++i)
        s[16+i] = (s[6]+4096*i) | (i == 0 || i == 2 ? 1 : 2);
    s[23] = 64;
    s[24] = UINT64_C(0x40200311e0f);
    s[25] = 0x01080201;
    s[26] = s[11] | 4;
    s[29] = UINT64_C(0x017f1e0f00000000);
}
#endif
