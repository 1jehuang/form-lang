extern uint64_t haFill(uint64_t, uint64_t) __asm__("fk_2_haFill");

static int testHdaSamples(void) {
    _Alignas(128) static unsigned char arena[128 + 16384 + 128];
    unsigned char *pcm = arena + 128;
    const uint64_t p = (uint64_t)(uintptr_t)pcm;
    const uint64_t badSizes[] = {0, 1, 16383, 16385, UINT64_MAX};
    memset(arena, 0xa5, sizeof arena);
    for (size_t k = 0; k < sizeof badSizes / sizeof badSizes[0]; ++k)
        if (haFill(p, badSizes[k]) != 0) return __LINE__;
    for (size_t k = 1; k < 128; ++k)
        if (haFill((uint64_t)(uintptr_t)(pcm + k), 16384) != 0) return __LINE__;
    if (haFill(0, 16384) != 0) return __LINE__;
    if (haFill(UINT64_MAX - 127, 16384) != 0) return __LINE__;
    for (size_t k = 0; k < sizeof arena; ++k)
        if (arena[k] != 0xa5) return __LINE__;
    if (haFill(p, 16384) != 1) return __LINE__;
    for (int i = 0; i < 4096; ++i) {
        int x = i % 128;
        int y = x < 32 ? x : x < 96 ? 64 - x : x - 128;
        uint16_t left = (uint16_t)(32 * y), right = (uint16_t)(-16 * y);
        const unsigned char *f = pcm + 4 * i;
        if (f[0] != (left & 255) || f[1] != (left >> 8) ||
            f[2] != (right & 255) || f[3] != (right >> 8)) return __LINE__;
    }
    for (size_t k = 0; k < 128; ++k)
        if (arena[k] != 0xa5 || pcm[16384 + k] != 0xa5) return __LINE__;
    return 0;
}
