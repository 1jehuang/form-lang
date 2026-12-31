/* Memory-only test for the checked EfiTables module. Link into a low,
 * non-PIE caller. Table addresses are inside this array. Leaf addresses
 * are inert numbers, never dereferenced. No mappings or CR3 changes. */
extern uint64_t smTables(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
    __asm__("fk_5_smTables");

static _Alignas(4096) uint64_t apStorage[0x200000 / 8];

struct apCase {
    uint64_t base, vector, text, limit, first;
};
struct apWalk {
    uint8_t seen[112];
    unsigned leaves, hugeRO, hugeRW;
    uint64_t *vector, *text, *data, *gap, *archive, *heap;
    uint64_t *vectorLink, *textLink, *split, *hugeArchive, *hugeHeap;
};

static uint64_t apExpected(const struct apCase *c, uint64_t va) {
    uint64_t nx = UINT64_C(1) << 63;
    if (va == c->vector || (c->text <= va && va < c->limit)) return va | 1;
    if (va < c->base || va >= c->base + 0x40000000) return 0;
    uint64_t off = va - c->base;
    if ((0x40000 <= off && off < 0x50000) || (0xc0000 <= off && off < 0x100000)
        || va >= c->first) return va | nx | 3;
    if (off >= 0x111000) return va | nx | 1;
    return 0;
}

/* Independently resolve all 512 subpages, including all non-frame bits.
 * Frame equality to each distinct virtual path excludes physical aliases. */
static int apHuge(const struct apCase *c, struct apWalk *w, uint64_t va, uint64_t *pde) {
    uint64_t v = *pde;
    uint64_t frame = v & UINT64_C(0xffe00000);
    uint64_t flags = v & UINT64_C(0xffffffff001fffff);
    if (frame != va) return __LINE__;
    if (c->base + 0x111000 <= va && va + 0x200000 <= c->first) {
        if (flags != UINT64_C(0x8000000000000081)) return __LINE__;
        if (!w->hugeRO++) w->hugeArchive = pde;
    } else if (c->first <= va && va + 0x200000 <= c->base + 0x40000000) {
        if (flags != UINT64_C(0x8000000000000083)) return __LINE__;
        if (!w->hugeRW++) w->hugeHeap = pde;
    } else return __LINE__;
    for (unsigned off = 0; off < 0x200000; off += 4096) {
        uint64_t resolved = (frame + off) | (flags ^ 128);
        if (resolved != apExpected(c, va + off)) return __LINE__;
        ++w->leaves;
    }
    return 0;
}

/* Derive virtual addresses from paths, never from the builder's PT key.
 * Verify all pointer bits, role bounds and uniqueness before following. */
static int apVisit(const struct apCase *c, struct apWalk *w, uint64_t table,
                   unsigned shift, uint64_t prefix) {
    uint64_t root = c->base + 0x50000;
    if (table < root || table >= c->base + 0xc0000 || (table & 4095)) return __LINE__;
    unsigned page = (unsigned)((table - root) / 4096);
    if (w->seen[page]) return __LINE__;
    if ((shift == 39 && page != 0) || (shift == 30 && page != 1) ||
        (shift == 21 && (page < 2 || page > 5)) || (shift == 12 && (page < 6 || page > 12)))
        return __LINE__;
    w->seen[page] = 1;
    uint64_t *words = (uint64_t *)(uintptr_t)table;
    unsigned before = w->leaves;
    for (unsigned i = 0; i < 512; ++i) {
        uint64_t va = prefix | ((uint64_t)i << shift);
        uint64_t v = words[i];
        if (shift == 21 && (v & 128)) {
            int err = apHuge(c, w, va, words + i);
            if (err) return err;
            continue;
        }
        if (shift != 12) {
            if (!v) continue;
            if ((v & UINT64_C(0xffffffff00000fff)) != 3) return __LINE__;
            if (shift == 21) {
                if (va == 0) w->vectorLink = words + i;
                if (va == (c->text & ~UINT64_C(0x1fffff))) w->textLink = words + i;
                if (va == (c->first & ~UINT64_C(0x1fffff))) w->split = words + i;
            }
            int err = apVisit(c, w, v - 3, shift - 9, va);
            if (err) return err;
            continue;
        }
        if (v != apExpected(c, va)) return __LINE__;
        w->leaves += v != 0;
        if (va == c->vector) w->vector = words + i;
        if (va == c->text) w->text = words + i;
        if (va == c->base + 0x40000) w->data = words + i;
        if (va == root) w->gap = words + i;
        if (va == c->base + 0x111000) w->archive = words + i;
        if (va == c->first) w->heap = words + i;
    }
    return before == w->leaves ? __LINE__ : 0;
}

static uint64_t apWholeBlocks(uint64_t lo, uint64_t hi) {
    uint64_t aligned = (lo + 0x1fffff) & ~UINT64_C(0x1fffff);
    return aligned < hi ? (hi - aligned) / 0x200000 : 0;
}

static int apInspect(const struct apCase *c, struct apWalk *w) {
    memset(w, 0, sizeof *w);
    uint64_t root = c->base + 0x50000;
    int err = apVisit(c, w, root, 39, 0);
    if (err) return err;
    /* All nonzero leaves are legal and distinct. Equality of cardinality
     * also rules out a whole missing subtree, invisible to a local scan. */
    if (w->leaves != 1 + (c->limit - c->text) / 4096 + 16 + 64 + (1024 * 256 - 0x111))
        return __LINE__;
    if (w->hugeRO != apWholeBlocks(c->base + 0x111000, c->first) ||
        w->hugeRW != apWholeBlocks(c->first, c->base + 0x40000000)) return __LINE__;
    for (unsigned i = 0; i < 112; ++i) {
        if (w->seen[i]) continue;
        const uint64_t *unused = (const uint64_t *)(uintptr_t)(root + i * 4096);
        for (unsigned j = 0; j < 512; ++j) if (unused[j]) return __LINE__;
    }
    return 0;
}

static int apCanaries(uint64_t active) {
    for (size_t i = 0; i < sizeof apStorage / sizeof apStorage[0]; ++i) {
        uint64_t p = (uintptr_t)(apStorage + i);
        if (active && active + 0x50000 <= p && p < active + 0xc0000) continue;
        if (apStorage[i] != UINT64_C(0xa5a5a5a5a5a5a5a5)) return __LINE__;
    }
    return 0;
}

static int apRejectChange(const struct apCase *c, uint64_t *where, uint64_t value) {
    struct apWalk changed;
    uint64_t old = *where;
    *where = value;
    int rejected = apInspect(c, &changed);
    *where = old;
    return rejected != 0;
}

static int apCheck(const struct apCase *c, int mutate) {
    struct apWalk w;
    memset(apStorage, 0xa5, sizeof apStorage);
    uint64_t root = smTables(c->base, c->vector, c->text, c->limit, c->first);
    if (root != c->base + 0x50000 || apCanaries(c->base)) return __LINE__;
    int err = apInspect(c, &w);
    if (err || !mutate) return err;
    if (!w.vector || !w.text || !w.data || !w.gap || !w.archive || !w.heap || !w.split ||
        !w.vectorLink || !w.textLink || !w.hugeArchive || !w.hugeHeap) return __LINE__;
    uint64_t *pml = (uint64_t *)(uintptr_t)root;
    uint64_t *ro = w.hugeArchive, *rw = w.hugeHeap;
    uint64_t splitRW = (c->first & ~UINT64_C(0x1fffff)) | UINT64_C(0x8000000000000083);
    if (!apRejectChange(c, w.vector, *w.vector | 2) ||
        !apRejectChange(c, w.text, *w.text | 4) ||
        !apRejectChange(c, w.data, *w.data ^ (UINT64_C(1) << 63)) ||
        !apRejectChange(c, w.archive, *w.archive | 2) ||
        !apRejectChange(c, w.heap, *w.data) || !apRejectChange(c, w.heap, 0) ||
        !apRejectChange(c, w.gap, root | 1) || !apRejectChange(c, pml, *pml | 128) ||
        !apRejectChange(c, pml, root | 3) || !apRejectChange(c, pml, root + 0x70003) ||
        !apRejectChange(c, pml + 1, *pml) || !apRejectChange(c, w.textLink, *w.vectorLink) ||
        !apRejectChange(c, w.split, splitRW) || !apRejectChange(c, ro, *ro | 2) ||
        !apRejectChange(c, rw, *rw ^ 2) || !apRejectChange(c, ro, *ro | 4) ||
        !apRejectChange(c, rw, *rw ^ (UINT64_C(1) << 63)) || !apRejectChange(c, ro, *ro ^ 128) ||
        !apRejectChange(c, rw, *rw | 256) || !apRejectChange(c, ro, *ro | 4096) ||
        !apRejectChange(c, ro, *ro | 8192) || !apRejectChange(c, rw, *rw | (UINT64_C(1) << 48)) ||
        !apRejectChange(c, rw, *ro | 2) || !apRejectChange(c, ro, 0)) return __LINE__;
    return apInspect(c, &w);
}

static int testApTables(void) {
    /* Pick unaligned archive and heap edges for the corruption controls.
     * Both left and right adjacent text can share an arena PT. */
    uint64_t start = (uintptr_t)apStorage;
    if (start < 0x400000 || start >= 0x30000000 || (start & 4095)) return __LINE__;
    uint64_t b = start + 0x1000;
    uint64_t high = b + ((b & 0x100000) ? 0 : 0x100000);
    if (b & 0x100000) b += 0x100000;
    if (!(b & 0xfffff) || (b & 0xfffff) == 0xef000) b += 0x1000;
    uint64_t aligned = (start + 0xfffff) & ~UINT64_C(0xfffff);
    uint64_t split = aligned + ((aligned & 0x100000) ? 0x20100000 : 0x20200000);
    uint64_t top = b + 0x40000000;
    const struct apCase good[] = {
        {b, 0x10000, b - 4096, b, b + 0x20200000},
        {b, 0x9f000, top, top + 0x40000, b + 0x200000},
        {b, 0x80000, 0xbffe0000, 0xc0020000, b + 0x10100000},
        {high, 0x12000, 0xffffe000, 0xfffff000, high + 0x300000},
        {b, 0x40000, 0x400000, 0x401000, b + 0x20100000},
        {aligned, 0x30000, 0x7ffe0000, 0x80020000, split}
    };
    for (size_t i = 0; i < sizeof good / sizeof good[0]; ++i) {
        int err = apCheck(good + i, i == 0);
        if (err) return err;
    }
    /* Even a broken alignment guard is only given a private backing array.
     * Reject before any clearing, including when text crosses an arena edge. */
    uint64_t f = b + 0x200000;
    const struct apCase bad[] = {
        {b+1, 0x10000, top+4096, top+8192, f+1},
        {b, 0xf000, top, top+4096, f}, {b, 0xa0000, top, top+4096, f},
        {b, 0x10001, top, top+4096, f}, {b, 0x10000, 0x3ff000, 0x400000, f},
        {b, 0x10000, top+1, top+4096, f}, {b, 0x10000, top, top+4097, f},
        {b, 0x10000, top, top, f}, {b, 0x10000, top, top-4096, f},
        {b, 0x10000, 0xfffff000, UINT64_C(0x100000000), f},
        {b, 0x10000, top, top+0x41000, f}, {b, 0x10000, b-4096, b+4096, f},
        {b, 0x10000, top-4096, top+4096, f}, {b, 0x10000, b+0x50000, b+0x51000, f},
        {b, 0x10000, top, top+4096, b-4096}, {b, 0x10000, top, top+4096, f-0x100000},
        {b, 0x10000, top, top+4096, f+4096}, {b, 0x10000, top, top+4096, b+0x20300000},
        {b, 0x10000, top, top+4096, UINT64_MAX},
        {b, 0x10000, b+0xc000000, b+0xc001000, f},
        {b, 0x10000, top, top+4096, b+0x20201000}
    };
    memset(apStorage, 0xa5, sizeof apStorage);
    for (size_t i = 0; i < sizeof bad / sizeof bad[0]; ++i) {
        const struct apCase *c = bad + i;
        if (smTables(c->base, c->vector, c->text, c->limit, c->first)) return __LINE__;
    }
    return apCanaries(0);
}
