/* Disposable guest only. Real emitted loads and stores on private RAM.
 * PadBus.inc and PadSession.inc supply the pump/session entry declarations. */
#include "PadPort.h"

static _Alignas(4096) struct {
    uint64_t before[512];
    uint32_t bar[1024];
    uint64_t session[4496/8], d[16], after[512];
} ppRig;
static const uint64_t ppEpoch = UINT64_C(0x100001234);
static const uint64_t ppPage = (uintptr_t)ppRig.bar;
static const uint64_t ppRam = (uintptr_t)ppRig.session;
static const uint64_t ppBus = (uintptr_t)(ppRig.session+24);
static const uint64_t ppCtl = (uintptr_t)ppRig.d;
static const uint8_t ppPrefix[2] = {0x34,0x12};
static const uint8_t ppDescriptor[30] = {30,0,0,1,93,0,0x45,0x23,0x56,0x34,16,0,
                                        0,0,0,0,0x67,0x45,0x78,0x56,1,0,2,0,3,0};

static int ppBoot(unsigned speed) {
    memset(&ppRig,0xb7,sizeof ppRig);
    ppInit(ppRig.d,ppRig.bar,ppEpoch);
    ppRig.d[5] = speed;
    uint32_t *b = ppRig.bar;
    b[0x6c/4] = b[0x9c/4] = 1;
    b[0x30/4] = 0xfff;
    b[0x38/4] = b[0x3c/4] = 9;
    b[0x88/4] = 3;
    return tpStart(ppRam,0x1234,2) == 1;
}

static int ppNoWrite(uint64_t d, uint64_t bus, uint64_t bar, uint64_t epoch, uint64_t rights) {
    static uint8_t saved[sizeof ppRig];
    memcpy(saved,&ppRig,sizeof ppRig);
    return !ppStep(d,bus,bar,epoch,rights,10) && !memcmp(saved,&ppRig,sizeof ppRig);
}

static int ppDenied(void) {
    return ppNoWrite(ppCtl,ppBus,ppPage,ppEpoch,31);
}

/* Compare the entire arena on denial, including the portion of the
 * session BEFORE PadBus. Both valid boundaries are exactly adjacent. */
static int ppTestGrants(void) {
    if (!ppBoot(2)) return __LINE__;
    const uint64_t ds[] = {0,ppCtl+1,ppCtl-8,ppPage-120,ppPage+4088,ppRam,ppBus,
                           0x7fffffffff88,UINT64_MAX-127};
    for (size_t i=0;i<sizeof ds/sizeof ds[0];i++)
        if (!ppNoWrite(ds[i],ppBus,ppPage,ppEpoch,31)) return __LINE__;
    const uint64_t buses[] = {0,ppBus+1,ppBus+8,ppBus-8,ppPage,0x7fffffffef38,UINT64_MAX-15};
    for (size_t i=0;i<sizeof buses/sizeof buses[0];i++)
        if (!ppNoWrite(ppCtl,buses[i],ppPage,ppEpoch,31)) return __LINE__;
    const uint64_t pages[] = {0,ppPage+4,ppRam,ppPage-4096,0x800000000000,UINT64_MAX-4095};
    for (size_t i=0;i<sizeof pages/sizeof pages[0];i++)
        if (!ppNoWrite(ppCtl,ppBus,pages[i],ppEpoch,31)) return __LINE__;
    if (!ppNoWrite(ppCtl,ppBus,ppPage,0,31) || !ppNoWrite(ppCtl,ppBus,ppPage,0x1234,31) ||
        !ppNoWrite(ppCtl,ppBus,ppPage,ppEpoch,31+(1ULL<<32))) return __LINE__;
    for (unsigned bit=1;bit<=16;bit*=2)
        if (!ppNoWrite(ppCtl,ppBus,ppPage,ppEpoch,31^bit)) return __LINE__;
    static const struct { unsigned index; uint64_t value; } invalid[] = {
        {0,9},{1,0},{2,0},{3,4095},{3,4097},{3,0x100001000},{4,7},{4,120},{4,0x10000002c},
        {5,0},{5,3},{6,5},{6,65536},{7,7},{7,65536},{8,0x10000},{8,159},{8,0x1000000},
        {9,0},{9,1000001},{11,11},{13,0x1000}
    };
    for (size_t i=0;i<sizeof invalid/sizeof invalid[0];i++) {
        unsigned index = invalid[i].index;
        uint64_t save = ppRig.d[index];
        ppRig.d[index] = invalid[i].value;
        if (!ppDenied()) return __LINE__;
        ppRig.d[index] = save;
    }
    static const struct { unsigned off; uint32_t value; } mismatch[] = {
        {0xfc,0x40015744},{0xf8,0x31313129},{0xf8,UINT32_MAX},{0xf4,0xf0eca},
        {0xf4,0xe0fca},{0xf4,0xf0fc9},{0x70,0x27},{0x74,1},{0x78,1},{0x34,0x40}
    };
    for (size_t i=0;i<sizeof mismatch/sizeof mismatch[0];i++) {
        unsigned reg = mismatch[i].off/4;
        uint32_t save = ppRig.bar[reg];
        ppRig.bar[reg] = mismatch[i].value;
        if (!ppDenied()) return __LINE__;
        ppRig.bar[reg] = save;
    }
    uint64_t *s = ppRig.session;
    s[6] = 1;
    if (!ppDenied()) return __LINE__;
    s[6] = 2;
    /* The newly admitted phase allows precisely a combined 6 + 4. */
    s[0] = 11;
    s[29] = 6;
    if (!ppDenied()) return __LINE__;
    s[29] = 2;
    s[30] = 4;
    if (!ppDenied()) return __LINE__;
    s[0] = 12;
    s[29] = 6;
    if (!ppDenied() || !ppBoot(2)) return __LINE__;
    const unsigned slots[] = {0,24,25,26,27,28,29,30,31};
    for (size_t i=0;i<sizeof slots/sizeof slots[0];i++) {
        unsigned k = slots[i];
        uint64_t save = s[k];
        s[k] = UINT64_MAX;
        if (!ppDenied()) return __LINE__;
        s[k] = save;
    }
    return 0;
}

static uint64_t ppAt(uint64_t now) {
    return ppStep(ppCtl,ppBus,ppPage,ppEpoch,31,now);
}

static int ppTransaction(const uint8_t *wr, unsigned nw, const uint8_t *rd,
                         unsigned nr, uint64_t *now) {
    uint64_t *d = ppRig.d, *bus = ppRig.session+24;
    uint32_t *b = ppRig.bar;
    unsigned delayed = 0;
    for (unsigned tick=0;tick<256;tick++) {
        int err = ppFeed(d,ppBus,b,wr,nw,rd,nr);
        if (err) return err;
        uint64_t phase = d[0];
        if ((phase == 1 || phase == 2 || phase == 4) && !(delayed & (1u<<phase))) {
            delayed |= 1u<<phase;
            b[0x9c/4] ^= 1;
            if (ppAt((*now)++) != 1 || phase != d[0] || bus[0] == 2) return __LINE__;
            continue;
        }
        uint64_t status = ppAt((*now)++);
        if (!status || d[0] > 5 || (status == 1 && bus[0] == 2)) return __LINE__;
        if (phase == 1) {
            unsigned fast = d[5] == 2;
            if (b[0] != (fast ? 0x65u : 0x63u) || b[1] != 0x2c || b[0x30/4] ||
                b[0x38/4] || b[0x3c/4] || b[0x88/4] || b[0x6c/4] != 1 ||
                b[0x7c/4] != 0x10012 || b[5+fast*2] != 96 || b[6+fast*2] != 160 ||
                b[7-fast*2] || b[8-fast*2]) return __LINE__;
        }
        if (status == 2) {
            if (phase != 4 || delayed != 0x16 || d[0] || bus[0] != 2 || b[0x6c/4] ||
                b[0x9c/4] || d[15] || (nr && memcmp((uint8_t *)bus+208,rd,nr))) return __LINE__;
            return 0;
        }
    }
    return __LINE__;
}

/* Full backend-2 descriptor request (RESTART) and write-only SET_POWER,
 * through the real session handoff, at each supported clock selection. */
static int ppTestSession(unsigned speed) {
    static const uint8_t power[] = {0x67,0x45,0,8};
    uint64_t now = 0;
    if (!ppBoot(speed)) return __LINE__;
    int err = ppTransaction(ppPrefix,2,ppDescriptor,30,&now);
    if (err) return err;
    if (ppAt(now) || tpEvent(ppRam,1) != 1) return __LINE__;
    err = ppTransaction(power,4,0,0,&now);
    if (err) return err;
    if (tpEvent(ppRam,1) != 3 || ppRig.session[0] != 3) return __LINE__;
    return 0;
}

/* Exercise the full receive extent and 16-byte drain loop. All 16 bytes
 * of a given burst are equal because the synthetic register is plain RAM. */
static int ppTestBurst(void) {
    if (!ppBoot(2) || pbiReset(ppBus,0,4096,4096) != 1) return __LINE__;
    ppRig.session[0] = 9;
    uint64_t *d = ppRig.d, *s = ppRig.session+24;
    uint32_t *b = ppRig.bar;
    unsigned posted = 0, received = 0;
    for (unsigned tick=0;tick<4400;tick++) {
        b[0x9c/4] = b[0x6c/4];
        b[0x34/4] = 0x10;
        b[0x78/4] = 0;
        b[0x10/4] = 0xdeadbeef;
        if (d[0] == 3) {
            if (posted > received) {
                if (posted-received != 16) return __LINE__;
                b[0x34/4] |= 4;
                b[0x10/4] = 0x800 | (received>>4);
                b[0x78/4] = 16;
                received += 16;
            } else if (received == 4096) b[0x34/4] |= 0x200;
        }
        uint64_t status = ppAt(tick);
        if (s[4] != received || !status || d[0] > 5) return __LINE__;
        if ((d[0] == 3 || d[0] == 5) && d[14]) {
            if (++posted > 4096 || b[0x10/4] != (posted == 4096 ? 0x300u : 0x100u)) return __LINE__;
        }
        if (status == 2) {
            if (received != 4096 || posted != received || d[0] || s[0] != 2) return __LINE__;
            for (unsigned i=0;i<4096;i++)
                if (((uint8_t *)s)[208+i] != (i>>4)) return __LINE__;
            for (unsigned i=0;i<512;i++)
                if (ppRig.before[i] != UINT64_C(0xb7b7b7b7b7b7b7b7) ||
                    ppRig.after[i] != ppRig.before[i]) return __LINE__;
            return 0;
        }
    }
    return __LINE__;
}

static int ppArmed(void) {
    if (!ppBoot(2)) return 0;
    for (unsigned i=0;i<3;i++)
        if (ppFeed(ppRig.d,ppBus,ppRig.bar,ppPrefix,2,ppDescriptor,30) ||
            ppAt(i) != 1 || ppRig.d[0] != i+1) return 0;
    return 1;
}

static int ppTestFaults(void) {
    uint64_t *d = ppRig.d, *s = ppRig.session+24;
    uint32_t *b = ppRig.bar;
    static const struct { unsigned off; uint32_t value; } faults[] = {
        {0x34,0x240},{0x34,0x208},{0x34,0x200},{0x34,0x800},{0x34,0x1000},
        {0x34,UINT32_MAX},{0x74,17},{0x78,17},{0x78,1},{0x9c,0},{0x6c,0},
        {0x70,4},{0x70,UINT32_MAX}
    };
    for (size_t i=0;i<sizeof faults/sizeof faults[0];i++) {
        if (!ppArmed()) return __LINE__;
        b[0x80/4] = 0x12345678;
        b[faults[i].off/4] = faults[i].value;
        uint64_t cause = b[0x34/4] & 0x40 ? ((uint64_t)b[0x34/4]<<32) | 0x12345678 : 0;
        if (ppAt(3) != 1 || d[0] > 7 || d[0] < 6 || s[0] != 5 || s[1] ||
            b[0x10/4] != 0xdeadbeef || d[15] != cause) return __LINE__;
        for (unsigned step=4;step<6 && d[0] < 8;step++) {
            if (ppFeed(d,ppBus,b,ppPrefix,2,ppDescriptor,30)) return __LINE__;
            uint64_t v = ppAt(step);
            if (v != (d[0] != 8)) return __LINE__;
        }
        if (d[0] != 8 || (cause && d[15] != cause) || !ppDenied()) return __LINE__;
    }
    /* Force nonempty RX even though no reads were issued. Unlike the
     * sentinel case above this one is a syntactically valid byte. */
    if (!ppArmed()) return __LINE__;
    b[0x78/4] = 1;
    b[0x10/4] = 7;
    if (ppAt(3) != 1 || d[0] != 7 || s[0] != 5 || s[4]) return __LINE__;
    /* Synthetic readback fault: the mask is not latched. Never enable. */
    if (!ppBoot(1) || ppAt(0) != 1) return __LINE__;
    b[0x9c/4] = 0;
    b[0x30/4] = 1;
    if (ppAt(1) != 1 || d[0] != 7 || b[0x6c/4]) return __LINE__;
    return 0;
}

static int ppTestRecovery(void) {
    uint32_t *b = ppRig.bar;
    uint64_t *d = ppRig.d, *s = ppRig.session+24;
    if (!ppArmed() || ppAt(3) != 1 || d[0] != 5 || b[4] != 0x34) return __LINE__;
    if (!ppNoWrite(ppCtl,ppBus,ppPage,ppEpoch,30) ||
        !ppNoWrite(ppCtl,ppBus,ppPage,ppEpoch-1,31)) return __LINE__;
    /* Early STOP blocks the second word, even with free space. An active
     * hold needs software ABORT. Wait for bit 1 to clear before disabling. */
    b[0x34/4] = 0x200;
    b[0x70/4] = 0x27;
    if (ppAt(4) != 1 || d[0] != 6 || b[0x6c/4] != 3 || s[0] != 5 || b[4] != 0x34 ||
        ppAt(5) != 1 || d[0] != 6) return __LINE__;
    if (ppFeed(d,ppBus,b,ppPrefix,2,ppDescriptor,30) || ppAt(6) != 1 || d[0] != 7 ||
        b[0x6c/4] || d[15] != UINT64_C(0x4000010000)) return __LINE__;
    /* A second fault cannot overwrite the original source. */
    b[0x9c/4] = 0;
    b[0x80/4] = 2;
    if (ppAt(7) != 1 || d[0] != 7 || d[15] != UINT64_C(0x4000010000)) return __LINE__;
    b[0x34/4] = 0;
    if (ppAt(8) || d[0] != 8 || !ppDenied()) return __LINE__;
    return 0;
}

static int ppTestLimits(void) {
    uint64_t *d = ppRig.d;
    /* No deadline addition or wrapping. Equality is already a timeout. */
    if (!ppArmed() || ppAt(1000000) != 1 || d[0] != 7 ||
        ppAt(1010000) || d[0] != 9 || !ppDenied()) return __LINE__;
    if (!ppArmed() || ppAt(1) != 1 || d[0] != 7 || ppAt(0) || d[0] != 9) return __LINE__;
    if (!ppBoot(2) || ppAt(UINT64_MAX-1) != 1 || ppAt(UINT64_MAX) != 1 ||
        d[0] != 1 || ppAt(0) != 1 || d[0] != 7) return __LINE__;
    /* Stopped clock and never-acknowledged disable in both intervals. */
    if (!ppBoot(2) || ppAt(0) != 1) return __LINE__;
    for (unsigned i=0;i<16384;i++) if (ppAt(0) != 1 || d[0] != 1) return __LINE__;
    if (ppAt(0) != 1 || d[0] != 7) return __LINE__;
    for (unsigned i=0;i<4096;i++) if (ppAt(0) != 1 || d[0] != 7) return __LINE__;
    if (ppAt(0) || d[0] != 9 || !ppDenied()) return __LINE__;
    return 0;
}

static int testPadPort(void) {
    int err;
    if ((err=ppTestGrants()) || (err=ppTestSession(1)) || (err=ppTestSession(2)) ||
        (err=ppTestBurst()) || (err=ppTestFaults()) || (err=ppTestRecovery())) return err;
    return ppTestLimits();
}
