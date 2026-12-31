/* Memory-only fixture. All stores and table inspections are inside the
 * private array. Never dereference a table entry, vector, mailbox or MMIO
 * frame. The linked code is the checked smParkTables, not a C port. */
extern uint64_t fk_4_smParkTables(uint64_t, uint64_t, uint64_t, uint64_t);
static _Alignas(4096) uint64_t parkStorage[0x115000 / 8];

static int parkUniform(const uint64_t *p, unsigned bytes, uint64_t word) {
    for (unsigned i = 0; i < bytes / 8; ++i) if (p[i] != word) return 0;
    return 1;
}

/* Lane 15 denotes the separate bridge. Follow only the independently
 * expected *array indices*, checking every bit of each real pointer.
 * Derive the path from H, rather than assuming hard-coded table indices. */
static int parkTree(const uint64_t *b, uint64_t vector, unsigned mode, unsigned j) {
    const uint64_t h = UINT64_C(0xffffffff80000000), rw = UINT64_C(0x8000000000000003);
    const int bridge = j == 15;
    const uint64_t *root = b + (bridge ? 0x50 : 0x100 + j) * 512;
    const uint64_t *t = b + (bridge ? 0xb7 : 0x5d + 6*j) * 512;
    const uint64_t *pd = t + 512, *pt = pd + 512, *shadow = pt + 512;
    const uint64_t twin = 0x2f9000 + 8192*j;
    if (!bridge && !parkUniform(shadow + 512, 8192, 0)) return __LINE__;
    for (unsigned i = 0; i < 512; ++i) {
        uint64_t high = i == ((h >> 39) & 511) ? (uintptr_t)t | 3 : 0;
        uint64_t low = bridge && i == 0 ? (uintptr_t)(b + 0x51*512) | 3 : 0;
        if (root[i] != (high | low) || (!bridge && shadow[i] != high)) return __LINE__;
        if (t[i] != (i == ((h >> 30) & 511) ? (uintptr_t)pd | 3 : 0)) return __LINE__;
        if (pd[i] != (i == ((h >> 21) & 511) ? (uintptr_t)pt | 3 : 0)) return __LINE__;
        uint64_t va = h | ((uint64_t)i << 12);
        uint64_t want = va == h ? vector | 1 : 0;
        if (!bridge) {
            switch (va - h) {
            case 0x2000: want = twin | rw; break;
            case 0x4000: want = (twin + 4096) | rw; break;
            case 0x6000: if (mode == 1) want = 0xfee00000 | rw | 0x18; break;
            case 0x7000: want = (uintptr_t)shadow | rw; break;
            case 0x8000: want = (uintptr_t)(shadow + 512) | rw; break;
            case 0x9000: want = (uintptr_t)(shadow + 1024) | rw; break;
            case 0xa000: want = (uintptr_t)pt | rw; break;
            }
        }
        if (pt[i] != want) return __LINE__;
    }
    return 0;
}

/* Cover the entire window [B-4096,B+0x114000), including every inactive
 * lane, retired startup stack, spare page and archive canary. Only roots
 * for active lanes may lose their deliberately nonzero old contents. */
static int parkInspect(const uint64_t *b, uint64_t vector, unsigned count, unsigned mode) {
    const uint64_t stale = UINT64_C(0xa5a5a5a5a5a5a5a5);
    unsigned n = count - 1;
    if (!parkUniform(b - 512, 0x51000, stale) ||
        !parkUniform(b + 0x51*512, 0xc000, UINT64_C(0x5a5a5a5a5a5a5a5a)) ||
        !parkUniform(b + (0x5d + 6*n)*512, (15-n)*0x6000, 0) ||
        !parkUniform(b + 0xba*512, 0x6000, 0) ||
        !parkUniform(b + 0xc0*512, 0x40000, stale) ||
        !parkUniform(b + (0x100 + n)*512, (0x14-n)*4096, stale)) return __LINE__;
    int err = parkTree(b, vector, mode, 15);
    for (unsigned j = 0; j < n && !err; ++j) err = parkTree(b, vector, mode, j);
    return err;
}

/* Test the observer itself. Cross-lane parents, mailbox and stack,
 * writable SIPI aliases, user links, guard holes, live remap, bad cache
 * attributes, stale low pages and nonzero PML4 entries must all fail. */
static int parkCorrupt(uint64_t *b, uint64_t vector, unsigned mode, unsigned j) {
    uint64_t *root = b + (j == 15 ? 0x50 : 0x100 + j)*512;
    uint64_t *top = b + (j == 15 ? 0xb7 : 0x5d + 6*j)*512;
    uint64_t *pd = top + 512, *pt = pd + 512, *s = pt + 512;
    unsigned other = (j + 1) % 15;
    uint64_t wrong = (uintptr_t)(b + (0x5d + 6*other)*512) | 3;
    uint64_t rw = UINT64_C(0x8000000000000003);
    uint64_t peer = (0x2f9000 + 8192*other) | rw;
    struct change { uint64_t *at, value; };
    const struct change all[] = {
        {root, j == 15 ? 0 : wrong}, {root + 511, wrong}, {root + 510, wrong},
        {top + 510, top[510] | 4}, {top + 511, wrong}, {pd, *pd | 128},
        {pt, vector | 3}, {pt + 1, vector | rw}, {pt + 11, peer}, {pt + 511, 1},
        {pt + 6, UINT64_C(0x80000000fee00003)}
    };
    for (size_t k = 0; k < sizeof all / sizeof all[0]; ++k) {
        uint64_t old = *all[k].at;
        *all[k].at = all[k].value;
        int err = parkTree(b, vector, mode, j);
        *all[k].at = old;
        if (!err) return __LINE__;
    }
    if (j == 15) return 0;
    const struct change lane[] = {
        {s, wrong}, {s + 511, wrong}, {s + 512, wrong}, {s + 1024, wrong},
        {root + 260, 1}, {pt + 2, peer}, {pt + 2, pt[2] | 4}, {pt + 3, peer},
        {pt + 4, peer + 4096}, {pt + 4, pt[4] ^ (UINT64_C(1) << 63)}, {pt + 5, peer},
        {pt + 6, mode == 1 ? 0 : UINT64_C(0x80000000fee0001b)},
        {pt + 7, pt[8]}, {pt + 8, pt[9]}, {pt + 9, pt[10]}, {pt + 10, peer}
    };
    for (size_t k = 0; k < sizeof lane / sizeof lane[0]; ++k) {
        uint64_t old = *lane[k].at;
        *lane[k].at = lane[k].value;
        int err = parkTree(b, vector, mode, j);
        *lane[k].at = old;
        if (!err) return __LINE__;
    }
    return 0;
}

static int parkBuild(uint64_t *b, uint64_t vector, unsigned count, unsigned mode, int mutate) {
    memset(b - 512, 0xa5, 0x115000);
    memset(b + 0x50*512, 0, 0x70000);
    b[0x50*512] = (uintptr_t)(b + 0x51*512) | 3;
    memset(b + 0x51*512, 0x5a, 0xc000);
    if (fk_4_smParkTables((uintptr_t)b, vector, count, mode) != 1) return __LINE__;
    int err = parkInspect(b, vector, count, mode);
    if (err || !mutate) return err;
    if (count != 16) return __LINE__;
    for (unsigned j = 0; j < 16; ++j) {
        err = parkCorrupt(b, vector, mode, j);
        if (err) return err;
    }
    return parkInspect(b, vector, count, mode);
}

static int testParkTables(void) {
    uint64_t *b = parkStorage + 512;
    uint64_t base = (uintptr_t)b;
    if ((base & 4095) || base < 0x400000 || base > 0x80000000) return __LINE__;
    for (unsigned mode = 1; mode <= 2; ++mode) {
        for (unsigned n = 1; n <= 16; ++n) {
            int err = parkBuild(b, 0x10000, n, mode, n == 16);
            if (err) return err;
            err = parkBuild(b, 0x9f000, n, mode, 0);
            if (err) return err;
        }
    }
    const uint64_t bad[][4] = {
        {base+1,0x10000,2,1}, {base+4095,0x10000,16,2},
        {base,0xf000,1,1}, {base,0x10001,1,2}, {base,0x9ffff,16,1},
        {base,0xa0000,1,1}, {base,UINT64_C(0x100010000),16,2}, {base,UINT64_MAX,1,1},
        {base,0x10000,0,1}, {base,0x10000,17,2}, {base,0x10000,UINT64_MAX,2},
        {base,0x10000,UINT64_C(0x100000001),1}, {base,0x10000,1,0}, {base,0x10000,16,3},
        {base,0x10000,2,0x101}, {base,0x10000,2,0x202}, {base,0x10000,1,UINT64_MAX},
        {base,0x10000,1,UINT64_C(0x100000002)}
    };
    memset(parkStorage, 0xa5, sizeof parkStorage);
    for (size_t i = 0; i < sizeof bad / sizeof bad[0]; ++i) {
        if (fk_4_smParkTables(bad[i][0], bad[i][1], bad[i][2], bad[i][3]) != 0 ||
            !parkUniform(parkStorage, sizeof parkStorage, UINT64_C(0xa5a5a5a5a5a5a5a5))) return __LINE__;
    }
    return 0;
}
