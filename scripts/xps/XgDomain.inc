/* Disposable guest only. Simulated snapshots and private memory, no hardware. */
#include "xg_fixture.h"

extern uint64_t xgDomain(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
    __asm__("fk_6_xgDomain");
extern uint64_t xgDomainCheck(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
    __asm__("fk_6_xgDomainCheck");
extern uint64_t xgdPreflight(uint64_t, uint64_t) __asm__("fk_2_xgPreflight");
extern uint64_t xgdActive(uint64_t, uint64_t, uint64_t) __asm__("fk_3_xgGrant");

/* Adjacent control page, arena, BAR surrogate, allocator (with padding),
 * tables, then a canary page. Check the entire span, not just the output. */
static _Alignas(4096) uint64_t xgdRam[22 * 512];
static uint64_t xgdShadow[22 * 512];
static const unsigned xgdAccess[7] = {1, 2, 1, 2, 2, 2, 2};

static void xgdSeed(uint64_t root, uint64_t epoch, uint64_t iova) {
    uint64_t *s = xgdRam, *g = s + 12*512;
    memset(s, 0xa5, sizeof xgdRam);
    xgvGrant(s, (uintptr_t)(s + 8*512), (uintptr_t)(s + 512), root + 0x4000, epoch);
    s[9] = iova;
    memcpy(g, s, 80);
    g[10] = (uintptr_t)(g + 512);
    g[11] = root;
    g[12] = 0x8000;
    g[13] = s[6];
    g[14] = epoch;
    g[15] = 31;
    g[16] = g[17] = g[19] = 0;
    g[18] = epoch - 1;
}

static int xgdDenied(uint64_t s, uint64_t epoch, uint64_t bar, uint64_t g,
                     uint64_t out, uint64_t size) {
    memcpy(xgdShadow, xgdRam, sizeof xgdRam);
    return xgDomain(s, epoch, bar, g, out, size) || memcmp(xgdShadow, xgdRam, sizeof xgdRam) ||
           xgDomainCheck(s, epoch, bar, g, out, size) || memcmp(xgdShadow, xgdRam, sizeof xgdRam);
}

/* Independent, bounded VT-d 4.1 walk for untagged, untranslated memory
 * requests outside the interrupt range. No pointer from t is dereferenced.
 * Access 1/2 = ordinary read/write, 0 = zero-length read (no data).
 * Numbers classify single conditions from section 7.1.3, Table 26. They
 * are not a hardware log or predictions of priority for multiple faults.
 * 0xff denotes an unexpected shape, not an architectural fault. */
static unsigned xgdWalk(const uint64_t *t, uint64_t root, unsigned rid, uint64_t io,
                        unsigned access, uint64_t *target) {
    uint64_t entry = t[rid >> 7];
    if (!(entry & 1)) return 0x39;
    if (entry != root + 0x1001) return 0xff;
    entry = t[512 + (rid & 127)*4];
    if (!(entry & 1)) return 0x41;
    if (entry != root + 0x2001 || t[513 + (rid & 127)*4]) return 0xff;
    if (!(t[1024] & 1)) return 0x51;
    if (t[1024] != root + 0x3001) return 0xff;
    if (!(t[1536] & 1)) return 0x59;
    if (t[1536] != root + 0x4089 || t[1537] != 2) return 0xff;
    if (io >> 42) return 0x84;
    unsigned permissions = 3;
    for (unsigned level = 0; level != 4; ++level) {
        unsigned index = (io >> (39 - level*9)) & 511;
        entry = t[(4 + level)*512 + index];
        permissions &= (unsigned)entry;
        if (!permissions) return 0x79;
        if (level < 3 && entry != root + (5 + level)*4096 + 3) return 0xff;
    }
    if (access && !(permissions & access)) return access == 2 ? 0x85 : 0x86;
    *target = (entry & ~UINT64_C(4095)) | (io & 4095);
    return 0;
}

static int xgdWalks(uint64_t *s, uint64_t root, uint64_t *t) {
    uint64_t io = s[9], pa = s[6], hit = 0;
    for (unsigned rid = 0; rid != 65536; ++rid) {
        unsigned fault = rid == 0x100 ? 0 : (rid >> 7) == 2 ? 0x41 : 0x39;
        if (xgdWalk(t, root, rid, io, 1, &hit) != fault || (!fault && hit != pa))
            return __LINE__;
    }
    for (unsigned page = 0; page < 512; ++page) {
        for (unsigned access = 0; access <= 2; ++access) {
            unsigned fault = page >= 7 ? 0x79 : !access || access == xgdAccess[page] ? 0 :
                             access == 1 ? 0x86 : 0x85;
            for (unsigned edge = 0; edge <= 4095; edge += 4095) {
                if (!access && edge) continue;
                uint64_t off = 4096*page + edge;
                if (xgdWalk(t, root, 0x100, io + off, access, &hit) != fault ||
                    (!fault && hit != pa + off)) return __LINE__;
            }
        }
    }
    if (xgdWalk(t, root, 0x100, 0, 1, &hit) != 0x79 ||
        xgdWalk(t, root, 0x100, io-1, 2, &hit) != 0x79 ||
        xgdWalk(t, root, 0x100, io+0x200000, 2, &hit) != 0x79 ||
        xgdWalk(t, root, 0x100, UINT64_C(1)<<39, 2, &hit) != 0x79 ||
        xgdWalk(t, root, 0x100, UINT64_C(1)<<42, 1, &hit) != 0x84) return __LINE__;
    return 0;
}

static int testXgDomain(void) {
    uint64_t *s = xgdRam, *g = s + 12*512, *t = g + 512;
    uintptr_t control = (uintptr_t)s, grant = (uintptr_t)g, out = (uintptr_t)t;
    uintptr_t bar = (uintptr_t)(s + 8*512);
    uint64_t epoch = 7, root = 0x3000000, io = 0x2000000;
    xgdSeed(root, epoch, io);
#define XGD_ARGS control, epoch, bar, grant, out, 0x8000
    if (xgdPreflight(control, epoch) != 1 || xgdActive(control, epoch, 255) ||
        xgDomainCheck(XGD_ARGS)) return __LINE__;
    if (xgdDenied(control, epoch, bar, grant, out, 0x7fff) ||
        xgdDenied(control, epoch, bar, grant, out, 0x9000) ||
        xgdDenied(control, epoch, bar, grant+1, out, 0x8000) ||
        xgdDenied(control, epoch, bar, out-152, out, 0x8000) ||
        xgdDenied(control, epoch, bar, grant, out+1, 0x8000) ||
        xgdDenied(control, epoch, bar, grant, UINT64_MAX-4095, 0x8000) ||
        xgdDenied(control, epoch, bar, UINT64_MAX-151, out, 0x8000) ||
        xgdDenied(control, epoch, bar, control, out, 0x8000) ||
        xgdDenied(control, epoch, bar, grant, control, 0x8000) ||
        xgdDenied(control, epoch, bar, grant, s[7], 0x8000) ||
        xgdDenied(control, epoch, bar, s[7], out, 0x8000) ||
        xgdDenied(control, epoch, bar, grant, bar, 0x8000) ||
        xgdDenied(control, epoch, bar, bar, out, 0x8000) ||
        xgdDenied(bar, epoch, bar, grant, out, 0x8000) ||
        xgdDenied(control, epoch, bar-0x4000, grant, out, 0x8000) ||
        xgdDenied(control, epoch-1, bar, grant, out, 0x8000) ||
        xgdDenied(control, 0, bar, grant, out, 0x8000)) return __LINE__;
    for (unsigned i = 0; i < 20; ++i) {
        g[i] ^= 1;
        if (xgdDenied(XGD_ARGS)) return __LINE__;
        g[i] ^= 1;
    }
    for (unsigned i = 0; i < 24; ++i) {
        s[i] ^= 1;
        if (xgdDenied(XGD_ARGS)) return __LINE__;
        s[i] ^= 1;
    }
    g[15] |= 32;
    if (xgdDenied(XGD_ARGS)) return __LINE__;
    g[15] = 31;
    g[17] = UINT64_C(1)<<32;
    if (xgdDenied(XGD_ARGS)) return __LINE__;
    g[17] = 0;
    g[18] = UINT64_MAX;
    if (xgdDenied(XGD_ARGS)) return __LINE__;
    g[18] = epoch-1;
    s[0] = g[0] = 0xa3;
    if (xgdDenied(XGD_ARGS)) return __LINE__;
    s[0] = g[0] = 0x100;
    s[24] ^= UINT64_C(4)<<32; /* BME already set in the synthetic snapshot. */
    if (xgdDenied(XGD_ARGS)) return __LINE__;
    s[24] ^= UINT64_C(4)<<32;
    s[26] ^= 0x4000;
    if (xgdDenied(XGD_ARGS)) return __LINE__;
    s[26] ^= 0x4000;
    xgdSeed(0xff000, epoch, io);
    if (xgdPreflight(control, epoch) != 1 || xgdDenied(XGD_ARGS)) return __LINE__;
    xgdSeed(root, epoch, 0x40000000);
    if (xgdDenied(XGD_ARGS)) return __LINE__;
    xgdSeed(root, epoch, io);
    /* Three aliases exclusively with the prefix. The SL-only preflight
     * must succeed so that we observe the stronger domain check. */
    s[15] = root+0x3000;
    if (xgdPreflight(control, epoch) != 1 || xgdDenied(XGD_ARGS)) return __LINE__;
    xgdSeed(root, epoch, io);
    s[11] = root;
    s[26] = root | 4;
    if (xgdPreflight(control, epoch) != 1 || xgdDenied(XGD_ARGS)) return __LINE__;
    xgdSeed(root, epoch, io);
    s[6] = g[6] = g[13] = root-0x4000;
    for (unsigned i = 0; i < 7; ++i) s[16+i] = (s[6]+4096*i) | xgdAccess[i];
    if (xgdPreflight(control, epoch) != 1 || xgdDenied(XGD_ARGS)) return __LINE__;

    const uint64_t roots[] = {0x100000, 0x7fff8000, 0x3000000};
    const uint64_t iovas[] = {0x200000, 0x3fe00000, 0x2000000};
    for (unsigned i = 0; i < 3; ++i) {
        root = roots[i];
        io = iovas[i];
        epoch = i == 1 ? UINT64_MAX : 7;
        xgdSeed(root, epoch, io);
        if (!i) { /* Valid relocated BAR0 above 4 GiB, not a fixed address. */
            s[11] = UINT64_C(1)<<32;
            s[26] = s[11] | 4;
        }
        memcpy(xgdShadow, s, sizeof xgdRam);
        uint64_t *reservation = xgdShadow + 12*512;
        uint64_t *expected = reservation + 512, rt = root | 0x400;
        reservation[18] = epoch;
        reservation[19] = rt;
        memset(expected, 0, 0x8000);
        expected[2] = root + 0x1001;
        expected[512] = root + 0x2001;
        expected[1024] = root + 0x3001;
        expected[1536] = (root + 0x4000) | (2<<6) | (2<<2) | 1;
        expected[1537] = 2;
        expected[2048] = root + 0x5003;
        expected[2560] = root + 0x6003;
        expected[3072 + (io >> 21)] = root + 0x7003;
        for (unsigned j = 0; j < 7; ++j) expected[3584+j] = (s[6]+4096*j) | xgdAccess[j];
        if (xgDomain(XGD_ARGS) != rt || memcmp(xgdShadow, s, sizeof xgdRam) ||
            xgDomainCheck(XGD_ARGS) != rt || xgDomain(XGD_ARGS) ||
            xgDomainCheck(XGD_ARGS) != rt || memcmp(xgdShadow, s, sizeof xgdRam)) return __LINE__;
        int fault = xgdWalks(s, root, t);
        if (fault) return fault;
    }
    /* The last image is now held, CPU-visible only. */
    const unsigned missing[] = {2, 512, 1024, 1536, 2048, 2560, 3072+16, 3584};
    const unsigned reasons[] = {0x39, 0x41, 0x51, 0x59, 0x79, 0x79, 0x79, 0x79};
    for (unsigned j = 0; j < 8; ++j) {
        uint64_t hit, old = t[missing[j]];
        t[missing[j]] = 0;
        if (xgdWalk(t, root, 0x100, io, 1, &hit) != reasons[j] ||
            xgDomainCheck(XGD_ARGS)) return __LINE__;
        t[missing[j]] = old;
    }
    /* Every qword, including padding, matters. Widen each actual leaf
     * to read/write and vary the bit flipped in the other qwords. */
    for (unsigned j = 0; j < 4096; ++j) {
        uint64_t mask = j >= 3584 && j < 3591 ? 3 ^ xgdAccess[j-3584] :
                        UINT64_C(1) << (j & 63);
        t[j] ^= mask;
        if (xgDomainCheck(XGD_ARGS)) return __LINE__;
        t[j] ^= mask;
    }
    for (unsigned j = 0; j < 20; ++j) {
        g[j] ^= 1;
        if (xgDomainCheck(XGD_ARGS)) return __LINE__;
        g[j] ^= 1;
    }
    if (memcmp(xgdShadow, s, sizeof xgdRam) || xgDomainCheck(XGD_ARGS) != (root | 0x400))
        return __LINE__;
    /* Even a newer epoch cannot recycle the held allocation. */
    ++epoch;
    s[1] = g[1] = g[14] = epoch;
    if (xgdDenied(XGD_ARGS)) return __LINE__;
    --epoch;
    s[1] = g[1] = g[14] = epoch;
    /* Simulate independent leaf refresh and subsequent active evidence
     * solely in the private control snapshot. Never write a PCI register. */
    memcpy(s+16, t+3584, 56);
    s[24] |= UINT64_C(4)<<32;
    if (xgdActive(control, epoch, 255) != 1 || xgdDenied(XGD_ARGS)) return __LINE__;
    s[17] ^= 1;
    if (xgdActive(control, epoch, 255)) return __LINE__;
#undef XGD_ARGS
    return 0;
}
