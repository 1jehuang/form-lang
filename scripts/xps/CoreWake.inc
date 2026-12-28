extern uint64_t cwFacs(uint64_t, uint64_t) __asm__("fk_2_cwFacs");
extern uint64_t cwAdmit(uint64_t, uint64_t) __asm__("fk_2_cwAdmit");

static uint64_t cwChecked(uint8_t *p) {
    unsigned sum = 0;
    p[9] = 0;
    for (unsigned i = 0; i < 276; ++i) sum += p[i];
    p[9] = (uint8_t)(0u - sum);
    return cwFacs((uint64_t)(uintptr_t)p, 276);
}

static int testCoreWake(void) {
    uint8_t f[276] = {'F','A','C','P',20,1,0,0,6};
    uint8_t s[64] = {'F','A','C','S',64};
    uint64_t a = (uint64_t)(uintptr_t)f, b = (uint64_t)(uintptr_t)s;
    f[131] = 5;
    if (cwChecked(f)) return __LINE__;
    f[37] = 32;
    if (cwChecked(f) != 8192) return __LINE__;
    if (cwFacs(a,275) || cwFacs(0,276)) return __LINE__;
    f[275] = 1;
    if (cwFacs(a,276)) return __LINE__;
    f[131] = 6;
    f[133] = 32;
    if (cwChecked(f) != 8192) return __LINE__;
    f[136] = 1;
    if (cwChecked(f)) return __LINE__;
    f[37] = 0;
    if (cwChecked(f) != 0x100002000ULL) return __LINE__;
    const uint8_t changes[][2] = {{0,1},{4,1},{5,2},{8,1},{131,2},
        {114,16},{114,32},{114,192},{115,1},{132,1},{138,16}};
    for (size_t i = 0; i < sizeof changes / sizeof changes[0]; ++i) {
        f[changes[i][0]] ^= changes[i][1];
        if (cwChecked(f)) return __LINE__;
        f[changes[i][0]] ^= changes[i][1];
    }
    s[8] = 123;
    s[20] = 2;
    s[32] = 3;
    if (cwAdmit(b,64) != 1 || cwAdmit(b,63) || cwAdmit(0,64)) return __LINE__;
    for (unsigned i = 0; i < 64; ++i) {
        if (i >= 8 && i < 12) continue;
        for (unsigned bit = 1; bit <= 128; bit <<= 1) {
            s[i] ^= bit;
            if (cwAdmit(b,64) != (uint64_t)(i == 20 && bit == 1)) return __LINE__;
            s[i] ^= bit;
        }
    }
    return 0;
}
