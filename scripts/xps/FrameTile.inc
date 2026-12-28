extern uint64_t ftBand(uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_4_ftBand");
extern uint64_t ftMatch(uint64_t, uint64_t) __asm__("fk_2_ftMatch");

static uint32_t ftCanvas[32768 + 2], ftReference[32768 + 2];
static const uint32_t ftPalette[4] = {0x39dccb, 0x64adff, 0xb396ff, 0xffbd62};

static int testFrameTile(void) {
    uint32_t *a = ftCanvas + 1, *b = ftReference + 1;
    const uint64_t p = (uint64_t)(uintptr_t)a, q = (uint64_t)(uintptr_t)b;
    memset(ftCanvas, 0xa5, sizeof ftCanvas);
    memset(ftReference, 0xa5, sizeof ftReference);
    if (ftBand(0, 0, 1, 0) || ftBand(UINT64_MAX - 3, 0, 1, 0)) return __LINE__;
    if (ftBand(p + 1, 0, 1, 0) || ftBand(p, 0, 0, 0)) return __LINE__;
    if (ftBand(p, 0, 65, 0) || ftBand(p, 64, 64, 0)) return __LINE__;
    if (ftBand(p, UINT64_MAX, 64, 0) || ftBand(p, 0, 1, 4)) return __LINE__;
    if (memcmp(ftCanvas, ftReference, sizeof ftCanvas)) return __LINE__;
    if (ftMatch(0, q) || ftMatch(p, 0) || ftMatch(p + 1, q) || ftMatch(p, q + 1)) return __LINE__;
    if (ftMatch(UINT64_MAX - 3, q) || ftMatch(p, UINT64_MAX - 3)) return __LINE__;
    for (unsigned pass = 1; pass <= 67; ++pass) {
        unsigned n = pass <= 64 ? pass : 1;
        unsigned accent = (pass - 1) % 4;
        memset(a, 0xa5, 131072);
        memset(b, 0xa5, 131072);
        unsigned covered = 0;
        for (unsigned j = n; j; --j) {
            unsigned slot = j - 1, lo = slot * 128 / n, hi = j * 128 / n;
            uint32_t color = ftPalette[(slot + accent) % 4];
            if (ftBand(p, slot, n, accent) != hi - lo) return __LINE__;
            covered += hi - lo;
            for (unsigned y = lo; y < hi; ++y) {
                for (unsigned x = 0; x < 256; ++x) {
                    uint32_t rgb = 0x091329;
                    if (y + 1 < hi) {
                        if (x >= 5 && x <= 10) rgb = color;
                        if (x >= 16 && x < 240 && x % 8 != 7)
                            rgb = x - 16 < j * 224 / n ? color : 0x223551;
                    }
                    b[y * 256 + x] = rgb;
                }
            }
            if (memcmp(ftCanvas, ftReference, sizeof ftCanvas)) return __LINE__;
        }
        if (covered != 128 || ftMatch(p, q) != 1) return __LINE__;
    }
    for (unsigned i = 0; i < 32768; ++i) b[i] |= 0xff000000u;
    if (ftMatch(p, q) != 1 || ftMatch(p, p) != 1) return __LINE__;
    for (unsigned c = 0; c < 3; ++c) {
        unsigned index = c == 0 ? 0 : c == 1 ? 16384 : 32767;
        b[index] ^= 1u << (8 * c);
        if (ftMatch(p, q) != 0) return __LINE__;
        b[index] ^= 1u << (8 * c);
    }
    if (ftMatch(q, p) != 1) return __LINE__;
    return 0;
}
