/* Guest only. All apertures, authority, PCI and ACPI inputs are synthetic.
 * Physical numbers, including the unit and both BARs, are never pointers.
 * Dmar.inc, WlanDma.inc, WlanDomain.inc and XgDomain.inc precede this file. */
#include "xg_fixture.h"
extern uint64_t dualRoot(uint64_t, uint64_t) __asm__("fk_2_dualRoot");
extern uint64_t dualRootCheck(uint64_t, uint64_t) __asm__("fk_2_dualRootCheck");

/* One contiguous test allocation with guard pages, plus the SC arena from
 * WlanDma.inc. Independent physical ordering, including touching extents. */
static _Alignas(4096) uint64_t dualRam[44 * 512];

static uint64_t *dualSeed(uint64_t epoch) {
    uint64_t *d = dualRam + 512, *s = dualRam + 27*512;
    uint64_t *wifi = d + 0x200/8, *disk = d + 0x300/8, *cfg = d + 0x400/8;
    uint8_t *table = (uint8_t *)(dualRam + 41*512);
    memset(dualRam, 0, sizeof dualRam);
    memset(dualRam, 0x6b, 4096);
    memset(dualRam + 43*512, 0x79, 4096);
    memset(dualRam + 2*512, 0xa5, 0x12000);
    const uint64_t header[] = {epoch, 255, 0xa3, 0x100, 0x402, 0x402, 0, 0, epoch-1, 0};
    memcpy(d, header, sizeof header);
    const uint64_t spans[][3] = {
        {(uintptr_t)d,                 0x100000,   4096},
        {(uintptr_t)(dualRam+2*512),   0x101000,   4096},
        {(uintptr_t)(dualRam+3*512),   0x102000,   0x9000},
        {(uintptr_t)(dualRam+12*512),  0x10b000,   0x8000},
        {(uintptr_t)sdPayload,         0x200000,   0x300000},
        {(uintptr_t)(dualRam+20*512),  0x1000000,  0x7000},
        {(uintptr_t)s,                 0x1ff0000,  4096},
        {(uintptr_t)(dualRam+28*512),  0x9c400000, 0x4000},
        {(uintptr_t)(dualRam+32*512),  0x9c200000, 0x4000},
        {(uintptr_t)(dualRam+36*512),  0xfed92000, 4096},
        {(uintptr_t)(dualRam+37*512),  0x113000,   0x2000},
        {(uintptr_t)(dualRam+39*512),  0x115000,   0x2000},
        {(uintptr_t)table,             0x117000,   80},
        {(uintptr_t)(dualRam+42*512),  0x118000,   88}
    };
    memcpy(d + 0x80/8, spans, sizeof spans);
    domainSeed(d[0xe0/8], epoch, d[0x128/8], wifi, d[0xb0/8], d[0xb8/8],
               d[0xe8/8], 0x2000000);
    memcpy(sdPayload + 0xd018, d + 0x1b8/8, 8);
    cfg[0] = UINT64_C(0x402e4408086);
    cfg[1] = 0x02800001;
    cfg[2] = d[0x130/8] | 4;
    cfg[5] = UINT64_C(0x4110808600000000);
    /* Deliberately the SAME IOVA. The distinct DIDs and tables matter. */
    xgvGrant(s, d[0x140/8], d[0xf8/8], d[0xd0/8]+0x4000, epoch);
    memcpy(disk, s, 80);
    disk[10] = d[0xc8/8];
    disk[11] = d[0xd0/8];
    disk[12] = 0x8000;
    disk[13] = s[6];
    disk[14] = epoch;
    disk[15] = 31;
    disk[18] = epoch-1;
    memcpy(table, "DMAR", 4);
    table[8] = 1;
    table[36] = 41;
    dmUnit(table+48, 32, d[0x160/8]);
    dmScope(table+64, 0xa3);
    dmScope(table+72, 0x100);
    dmSeal(table, 80);
    return d;
}

/* Synthetic owner evidence. No visibility operation or actual activation. */
static uint64_t dualReleased(uint64_t *d, uint64_t epoch) {
    uint64_t rt = d[0xa0/8] | 0x400;
    if (dualRoot((uintptr_t)d, epoch) != rt || dualRootCheck((uintptr_t)d, epoch)) return 0;
    d[0x500/8] = epoch;
    d[0x508/8] = rt;
    d[0x510/8] = 0x12000;
    return dualRootCheck((uintptr_t)d, epoch);
}

static uint64_t dualShadow[44 * 512];

/* Expected full RAM image. No tests infer isolation merely from a matching
 * RTADDR. Independent layout calculations also cover all unused words. */
static void dualExpected(uint64_t epoch) {
    memcpy(dualShadow, dualRam, sizeof dualRam);
    uint64_t *d = dualShadow + 512, *joint = d + 512;
    memset(joint, 0, 0x12000);
    d[8] = epoch;
    d[9] = d[0xa0/8] | 0x400;
    for (unsigned did = 1; did <= 2; ++did) {
        uint64_t *g = d + (did == 1 ? 0x200 : 0x300)/8;
        uint64_t *t = dualShadow + (did == 1 ? 3 : 12)*512;
        uint64_t rid = did == 1 ? 0xa3 : 0x100;
        uint64_t base = g[11];
        g[18] = epoch;
        g[19] = base | 0x400;
        joint[rid>>7] = t[rid>>7] = (base+4096) | 1;
        t[512 + 4*(rid&127)] = (base+8192) | 1;
        t[1024] = (base+12288) | 1;
        t[1536] = g[5] | (2<<6) | (2<<2) | 1;
        t[1537] = did;
        t[2048] = (base+5*4096) | 3;
        t[2560] = (base+6*4096) | 3;
        for (unsigned j = 0; j < (did == 1 ? 2u : 1u); ++j)
            t[3072+(g[9]>>21)+j] = (base+(7+j)*4096) | 3;
        for (unsigned page = 0; page < (did == 1 ? 1024u : 7u); ++page) {
            unsigned access = did == 1 ? sdRights(page) : xgdAccess[page];
            if (access) t[3584+page] = (g[6]+4096*page) | access;
        }
    }
    memcpy(d+0x800/8, d, 0x440);
    memcpy(d+0xc40/8, dualShadow+27*512, 0x100);
    d[0x500/8] = epoch;
    d[0x508/8] = d[9];
    d[0x510/8] = 0x12000;
}

/* Bounded independent walk, no PA dereference. Return the DID or zero
 * for an absent entry or denied ordinary data access. 255 = malformed.
 * Requests are untagged and untranslated, outside the interrupt range. */
static unsigned dualWalk(unsigned rid, uint64_t io, unsigned access, uint64_t *target) {
    const uint64_t *d = dualRam+512, *t;
    uint64_t first = dualRam[2*512+(rid>>7)];
    if (!(first&1)) return 0;
    uint64_t base = (first & ~UINT64_C(4095)) - 4096;
    if (base == d[0xb8/8]) t = dualRam+3*512;
    else if (base == d[0xd0/8]) t = dualRam+12*512;
    else return 255;
    unsigned slot = 512 + 4*(rid&127);
    if (!(t[slot]&1)) return 0;
    if (first != base+0x1001 || t[slot] != base+0x2001 || t[slot+1] ||
        t[slot+2] || t[slot+3] || t[1024] != base+0x3001 ||
        t[1536] != base+0x4089 || t[1537] != (t == dualRam+3*512 ? 1u : 2u)) return 255;
    if (io >> 42) return 0;
    uint64_t next = t[1536] & ~UINT64_C(4095);
    unsigned pages = t[1537] == 1 ? 9 : 8;
    for (unsigned shift = 39; shift >= 12; shift -= 9) {
        if (next < base+0x4000 || next >= base+4096*pages || (next&4095)) return 255;
        uint64_t entry = t[(next-base)/8+((io>>shift)&511)];
        if ((entry & access) != access) return 0;
        if (entry & 0xffc) return 255;
        next = entry & ~UINT64_C(4095);
    }
    *target = next + (io&4095);
    return (unsigned)t[1537];
}

static int dualWalkAll(const uint64_t *d) {
    const uint64_t *wifi = d+0x200/8, *disk = d+0x300/8;
    uint64_t target = 0;
    for (unsigned rid = 0; rid < 65536; ++rid) {
        unsigned did = rid == 0xa3 ? 1 : rid == 0x100 ? 2 : 0;
        const uint64_t *g = did == 2 ? disk : wifi;
        if (dualWalk(rid, g[9], 1, &target) != did || (did && target != g[6])) return __LINE__;
    }
    for (unsigned did = 1; did <= 2; ++did) {
        const uint64_t *g = did == 1 ? wifi : disk, *other = did == 1 ? disk : wifi;
        unsigned rid = did == 1 ? 0xa3 : 0x100;
        for (unsigned page = 0; page < 1024; ++page) {
            unsigned rights = did == 1 ? sdRights(page) : page < 7 ? xgdAccess[page] : 0;
            for (unsigned edge = 0; edge <= 4095; edge += 4095) {
                uint64_t off = page*4096+edge;
                for (unsigned mode = 1; mode <= 2; ++mode) {
                    unsigned expect = rights&mode ? did : 0;
                    if (dualWalk(rid, g[9]+off, mode, &target) != expect ||
                        (expect && (target != g[6]+off || target-other[6] < other[8])))
                        return __LINE__;
                }
            }
        }
        if (dualWalk(rid, g[9]-1, 1, &target) || dualWalk(rid, UINT64_C(1)<<42, 1, &target) ||
            (g[9] != other[9] && dualWalk(rid, other[9], 1, &target))) return __LINE__;
    }
    return 0;
}

/* Every input fault below occurs before staging. Check all of the private
 * allocation, guard pages and the one SC state page a bind could change. */
static int dualDenied(uint64_t *d, uint64_t epoch) {
    uint8_t state[4096];
    memcpy(state, sdPayload+0xd000, sizeof state);
    memcpy(dualShadow, dualRam, sizeof dualRam);
    return dualRoot((uintptr_t)d, epoch) || dualRootCheck((uintptr_t)d, epoch) ||
           memcmp(dualShadow, dualRam, sizeof dualRam) || memcmp(state, sdPayload+0xd000, sizeof state);
}

static int dualOverlaps(void) {
    uint64_t *d = dualSeed(7);
    /* All 91 pairs in both address spaces. Hit the last page of the
     * earlier span, not just its first byte. No invalid VA is followed. */
    for (unsigned i = 1; i < 14; ++i) {
        for (unsigned j = 0; j < i; ++j) {
            for (unsigned side = 0; side < 2; ++side) {
                uint64_t *p = d+16+3*i, *q = d+16+3*j, saved = p[side];
                p[side] = q[side] + ((q[2]-1) & ~UINT64_C(4095));
                if (dualDenied(d, 7)) return __LINE__;
                p[side] = saved;
            }
        }
    }
    /* Cross-grant collisions with locally consistent owner records. These
     * survive XG preflight in isolation, but not joint admission. */
    uint64_t *g = d+0x300/8, *s = dualRam+27*512;
    d[0xd0/8] = g[11] = d[0xb8/8]+0x8000;
    g[5] = s[5] = g[11]+0x4000;
    if (xgdPreflight((uintptr_t)s, 7) != 1 || dualDenied(d, 7)) return __LINE__;
    d = dualSeed(7);
    d[0xc8/8] = g[10] = d[0xb0/8]+0x8000;
    if (xgdPreflight((uintptr_t)s, 7) != 1 || dualDenied(d, 7)) return __LINE__;
    d = dualSeed(7);
    d[0x118/8] = s[15] = d[0xb8/8];
    if (xgdPreflight((uintptr_t)s, 7) != 1 || dualDenied(d, 7)) return __LINE__;
    d = dualSeed(7);
    d[0x100/8] = g[13] = g[6] = s[6] = d[0xe8/8]+0xd000;
    for (unsigned j = 0; j < 7; ++j) s[16+j] = (s[6]+4096*j) | xgdAccess[j];
    if (xgdPreflight((uintptr_t)s, 7) != 1 || dualDenied(d, 7)) return __LINE__;
    d = dualSeed(7);
    d[0x130/8] = s[6];
    d[0x410/8] = s[6] | 4;
    if (dualDenied(d, 7)) return __LINE__;
    d = dualSeed(7);
    d[0x178/8] = d[0xe8/8]-4096; /* only completion overlaps */
    if (dualDenied(d, 7)) return __LINE__;
    d = dualSeed(7);
    d[0x188/8] = d[0x110/8]-4096;
    if (dualDenied(d, 7)) return __LINE__;
    return 0;
}

static int dualRefusals(void) {
    uint64_t *d = dualSeed(7), *s = dualRam+27*512;
    if (dualRoot(0,7) || dualRootCheck(0,7) || dualRoot((uintptr_t)d+8,7) ||
        dualRootCheck((uintptr_t)d+8,7) || dualRoot(UINT64_MAX-4095,7) ||
        dualRootCheck(UINT64_MAX-4095,7) || dualDenied(d,0) || dualDenied(d,8)) return __LINE__;
    const unsigned corrupt[] = {0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 0x80,
        0x200, 0x208, 0x278, 0x280, 0x288, 0x290, 0x298, 0x300, 0x308, 0x378,
        0x380, 0x388, 0x390, 0x398, 0x400, 0x410, 0x500, 0x508, 0x510, 0x800, 0xd38};
    for (unsigned i = 0; i < sizeof corrupt/sizeof *corrupt; ++i) {
        d[corrupt[i]/8] ^= 1;
        if (dualDenied(d,7)) return __LINE__;
        d[corrupt[i]/8] ^= 1;
    }
    for (unsigned i = 0; i < 14; ++i) {
        for (unsigned j = 0; j < 3; ++j) {
            uint64_t *field = d+16+3*i+j, saved = *field;
            *field = j == 2 ? 0 : UINT64_MAX-4095;
            if (dualDenied(d,7)) return __LINE__;
            *field = saved;
        }
    }
    d[1] |= 256;
    if (dualDenied(d,7)) return __LINE__;
    d[1] = 255;
    d[0x400/8] |= UINT64_C(4)<<32;
    if (dualDenied(d,7)) return __LINE__;
    d[0x400/8] ^= UINT64_C(4)<<32;
    s[24] |= UINT64_C(4)<<32;
    if (dualDenied(d,7)) return __LINE__;
    s[24] ^= UINT64_C(4)<<32;
    /* A valid offline grant for a different epoch is not a joint grant. */
    s[1] = d[0x308/8] = d[0x370/8] = 8;
    if (xgdPreflight((uintptr_t)s,8) != 1 || dualDenied(d,7)) return __LINE__;
    d = dualSeed(7);
    uint8_t *p = (uint8_t *)(dualRam+41*512);
    p[9] ^= 1;
    if (dualDenied(d,7)) return __LINE__;
    /* Valid checksum and two known endpoints, but a split DRHD route.
     * Neither choice of unit may silently ignore the other requester. */
    dmUnit(p+48,24,0xfed91000);
    dmScope(p+64,0xa3);
    dmUnit(p+72,24,0xfed92000);
    dmScope(p+88,0x100);
    dmSeal(p,96);
    d[0x1b0/8] = 96;
    if (dmSelect((uintptr_t)p,96,0xa3) != 0xfed91000 ||
        dmSelect((uintptr_t)p,96,0x100) != 0xfed92000 || dualDenied(d,7)) return __LINE__;
    d[0x160/8] = 0xfed91000;
    if (dualDenied(d,7)) return __LINE__;
    return 0;
}

static int dualImage(uint64_t epoch, int separate) {
    uint64_t *d = dualSeed(epoch), *s = dualRam+27*512;
    uint64_t *wifi = d+0x200/8, *disk = d+0x300/8;
    if (separate) {
        d[0xa0/8] = 0x7ffff000; /* highest admissible fresh root */
        disk[9] = s[9] = 0x3fe00000;
    }
    uint64_t rt = d[0xa0/8] | 0x400, phase = 1;
    uint8_t state[4096];
    memcpy(state, sdPayload+0xd000, sizeof state);
    memcpy(state, &phase, 8);
    memcpy(state+128, wifi+5, 8);
    dualExpected(epoch);
    if (dualRootCheck((uintptr_t)d,epoch) || dualReleased(d,epoch) != rt ||
        memcmp(dualShadow,dualRam,sizeof dualRam) || memcmp(state,sdPayload+0xd000,sizeof state) ||
        scDomainCheck(wifi[7],epoch,d[0x128/8],(uintptr_t)wifi,wifi[10],0x9000) != wifi[19] ||
        xgDomainCheck((uintptr_t)s,epoch,s[12],(uintptr_t)disk,disk[10],0x8000) != disk[19] ||
        dualRoot((uintptr_t)d,epoch) || dualRootCheck((uintptr_t)d,epoch) != rt) return __LINE__;
    int fault = dualWalkAll(d);
    if (fault) return fault;
    if (separate) return 0;
    /* No substitute release, truncated cleaning or previous answer. */
    const uint64_t invalid[][2] = {{0x500,epoch-1}, {0x508,wifi[19]}, {0x508,disk[19]},
        {0x510,0x1000}, {0x510,0x9000}, {0x510,0x11000}, {0x510,0x13000}};
    for (unsigned i = 0; i < sizeof invalid/sizeof *invalid; ++i) {
        uint64_t *x = d+invalid[i][0]/8, old = *x;
        *x = invalid[i][1];
        if (dualRootCheck((uintptr_t)d,epoch)) return __LINE__;
        *x = old;
    }
    /* Every sealed input word, including the last PCI byte. */
    for (unsigned i = 0; i < 0x540/8; ++i) {
        uint64_t bit = UINT64_C(1)<<(i&63);
        uint64_t *p = i < 0x440/8 ? d+i : s+(i-0x440/8);
        *p ^= bit;
        if (dualRootCheck((uintptr_t)d,epoch)) return __LINE__;
        *p ^= bit;
        d[0x800/8+i] ^= bit;
        if (dualRootCheck((uintptr_t)d,epoch)) return __LINE__;
        d[0x800/8+i] ^= bit;
    }
    /* Full joint page, including unreachable halves. Both originals must
     * still be exact even though the source root pages are not selected. */
    uint64_t *joint = dualRam+2*512;
    for (unsigned i = 0; i < 512; ++i) {
        joint[i] ^= 1;
        if (dualRootCheck((uintptr_t)d,epoch)) return __LINE__;
        joint[i] ^= 1;
    }
    for (unsigned which = 0; which < 2; ++which) {
        uint64_t *t = dualRam+(which ? 12 : 3)*512, *g = which ? disk : wifi;
        const unsigned slots[] = {0, (unsigned)(g[0]>>7), 512+4*(unsigned)(g[0]&127),
            1024, 1536, 1537, 2048, 2560, 3072+(unsigned)(g[9]>>21), 3584, 3585,
            3584+13, (unsigned)(g[12]/8-1)};
        for (unsigned j = 0; j < sizeof slots/sizeof *slots; ++j) {
            uint64_t bit = slots[j] == 3584 ? 2 : 1;
            t[slots[j]] ^= bit;
            if (dualRootCheck((uintptr_t)d,epoch)) return __LINE__;
            t[slots[j]] ^= bit;
        }
    }
    sdPayload[0xd000] ^= 1;
    if (dualRootCheck((uintptr_t)d,epoch)) return __LINE__;
    sdPayload[0xd000] ^= 1;
    dualRam[41*512] ^= 1;
    if (dualRootCheck((uintptr_t)d,epoch)) return __LINE__;
    dualRam[41*512] ^= 1;
    if (dualRootCheck((uintptr_t)d,epoch) != rt || memcmp(dualShadow,dualRam,sizeof dualRam) ||
        memcmp(state,sdPayload+0xd000,sizeof state)) return __LINE__;
    return 0;
}

static int testDualRoot(void) {
    int fault = dualOverlaps();
    if (!fault) fault = dualRefusals();
    if (!fault) fault = dualImage(7, 0);
    if (!fault) fault = dualImage(UINT64_MAX, 1);
    return fault;
}
