/* Guest-only, after DualUnit.inc. All addresses, endpoints and receipts are
 * synthetic. A negative test restores an independent RAM branch, never a
 * live transaction. Exercise only the real owner entry, not its helpers. */
extern uint64_t xgLease(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
    __asm__("fk_6_xgLease");

static uint64_t *xlT, *xlA, *xlBar, *xlS;
static uint64_t xlCommand, xlAck, xlConsumed;
static uint64_t xlFork[sizeof dualRam / sizeof *dualRam];
enum { XL_BLOCKS = 3, XL_SIZE = XL_BLOCKS * 512, XL_BUDGET = 3 };

static uint64_t xlCall(uint64_t epoch, uint64_t serial, uint64_t now) {
    return xgLease((uintptr_t)duD, (uintptr_t)duU, (uintptr_t)duM, epoch, serial, now);
}

/* The actual terminal dualUnit after all commands and exact completions.
 * Its last ticket has no lifetime beyond this transfer. Kill it entirely. */
static int xlSeed(void) {
    if (duSeed()) return __LINE__;
    for (unsigned i = 0; i < 10; ++i) {
        duWitness();
        if (i == 4) du32(duM, 0x1c, 0x04000000);
        if (i == 6) du32(duM, 0x1c, 0x44000000);
        if (i == 7) {
            duM[0x80/8] = 128;
            du32(duQ, 4096, (uint32_t)duC[15]);
        }
        if (i == 9) {
            du32(duM, 0x1c, 0xc4000000);
            memcpy(dualShadow, dualRam, sizeof dualRam);
            if (xlCall(DU_EPOCH, duU[17], duC[18]) || memcmp(dualShadow, dualRam, sizeof dualRam))
                return __LINE__; /* TES bit alone, before dualUnit accepted it */
        }
        if (duStep(i+1, duC[18])) return __LINE__;
    }
    if (duU[16] != 10 || duU[17] != 10 || duU[19] != 128) return __LINE__;
    memset(duC, 0, 4096);
    xlT = duU + 128;
    xlS = (uint64_t *)(uintptr_t)duD[0x110/8];
    xlA = (uint64_t *)(uintptr_t)duD[0xf8/8];
    xlBar = (uint64_t *)(uintptr_t)duD[0x140/8];
    xlBar[0] = xgvCap;
    xlBar[1] = 0x10400;
    memset(xlA, 0x5c, 0x7000);
    xlCommand = 0x402;
    xlAck = xlConsumed = 0;
    return 0;
}

/* A separate synthetic platform witness. Never promote the cold proposal
 * or change its header. Sample actual table leaves and a separate current
 * command. The permitted interval ends exactly at the namespace end. */
static void xlWitness(void) {
    uint64_t stage = duU[20], serial = duU[stage ? 21 : 17], tick = duU[stage ? 22 : 18]+1;
    uint64_t flags = !stage ? 0x10ff : stage < 7 ? 0x20ff : stage == 7 ? 0x40ff : 0x80ff;
    const uint64_t header[32] = {
        0x100, DU_EPOCH, 0x71, UINT64_C(0xe9de008cee690402), UINT64_C(0x12c89804f0efda),
        0x10f000, 0x1000000, (uintptr_t)xlA, 0x7000, 0x2000000, 0x30,
        0x9c200000, (uintptr_t)xlBar, 0x4000, 0x4000, 0x116000,
        0,0,0,0,0,0,0,64, (xlCommand<<32) | 0x00311e0f, 0x01080201,
        0x9c200004, 0, 0, UINT64_C(0x017f1e0f00000000), 0, 0
    };
    const uint64_t ticket[56] = {
        DU_EPOCH, (uintptr_t)duD, (uintptr_t)duU, (uintptr_t)duM, 0xfed92000, 0x101400,
        (uintptr_t)duQ, 0x113000, 8192, (uintptr_t)(dualRam+41*512), 80, 0xa3, 0x100,
        0x12000, 10000, 0xde67c0de, stage, serial, tick, flags, 0x402, xlCommand,
        0x101000, 4096, 0x102000, 0x9000, 0x10b000, 0x8000, 0x113000, 128, 0x114000, 4,
        stage && stage < 7 ? 255 : 0, duU[23], xlAck, xlConsumed,
        2, 1, xgvSize-XL_BLOCKS, XL_BLOCKS, XL_BUDGET, xgvCap, 0x10400,
        0x2006000, (uintptr_t)(xlA+6*512), 0x1006000, XL_SIZE, (uintptr_t)duC,
        UINT64_C(0x402e4408086), 0x02800001, 0x9c400004, 0, 0, UINT64_C(0x4110808600000000), 0, 0
    };
    memcpy(duC, header, sizeof header);
    memcpy(duC+16, dualRam+19*512, 7*8);
    memcpy(xlT, ticket, sizeof ticket);
}

/* The only permitted change on a pre-dispatch refusal is quarantine.
 * A repeated call must be inert, even after the bad input disappears. */
static int xlDeny(uint64_t epoch, uint64_t serial, uint64_t now) {
    uint64_t stage = duU[20];
    memcpy(dualShadow, dualRam, sizeof dualRam);
    dualShadow[(duU-dualRam)+20] = 255;
    if (xlCall(epoch, serial, now) || memcmp(dualShadow, dualRam, sizeof dualRam) ||
        xlCall(DU_EPOCH, xlT[17], xlT[18]) || memcmp(dualShadow, dualRam, sizeof dualRam))
        return __LINE__;
    duU[20] = stage;
    return 0;
}

static int xlReplace(uint64_t *p, uint64_t value) {
    uint64_t old = *p;
    if (old == value) return __LINE__;
    *p = value;
    int rc = xlDeny(DU_EPOCH, xlT[17], xlT[18]);
    *p = old;
    return rc;
}
static int xlFlip(uint64_t *p, uint64_t bits) { return xlReplace(p, *p ^ bits); }

/* Expected SQEs and doorbells for this particular depth-64/stride-4 run.
 * No copying command words from the code being checked. */
static void xlAdmin(uint64_t *a, uint64_t *b, unsigned seq) {
    const uint64_t commands[] = {6,UINT64_C(0x100000006),9,5,1,0,4};
    const unsigned pages[] = {4,5,0,3,2,0,0};
    const uint64_t dwords[] = {1,0,7,UINT64_C(0x1003f0001),UINT64_C(0x10007003f0001),1,1};
    uint64_t *slot = a + 8*seq;
    slot[0] = commands[seq] | ((seq+1)<<16);
    if (pages[seq]) slot[3] = 0x2000000 + 4096*pages[seq];
    slot[5] = dwords[seq];
    du32(b, 4096, seq+1);
}

/* Compare the complete joint fixture except the documented private drive
 * state. Check the latter's phase and exact data receipt separately. */
static int xlStep(unsigned next, unsigned phase) {
    uint64_t stage = duU[20], prev = duU[23], serial = xlT[17], now = xlT[18];
    uint64_t *u = dualShadow+(duU-dualRam), *a = dualShadow+(xlA-dualRam);
    uint64_t *bar = dualShadow+(xlBar-dualRam);
    memcpy(dualShadow, dualRam, sizeof dualRam);
    u[20] = next; u[21] = serial+1; u[22] = now; u[23] = phase;
    if (!stage) memcpy(u+24, xlT+36, 96);
    if (stage == 1) {
        memset(a, 0, 0x7000);
        du32(bar, 12, 0xffffffff);
        du32(bar, 20, 0x460001);
        du32(bar, 36, 0x3f003f);
        bar[5] = 0x2000000; bar[6] = 0x2001000;
    }
    if (stage == 2 && phase != prev) {
        if (prev >= 2) du32(bar, 4100, prev-1);
        if (phase <= 6) xlAdmin(a, bar, phase-2);
    }
    if (stage == 3) {
        const uint64_t read[8] = {UINT64_C(0x100010002),0,0,0x2006000,0,
                                  xgvSize-XL_BLOCKS,XL_BLOCKS-1,0};
        memcpy(a+2*512, read, sizeof read);
        du32(bar, 4104, 1);
    }
    if (stage == 4 && next == 5) du32(bar, 4108, 1);
    if (stage == 5) xlAdmin(a, bar, 5);
    if (stage == 6 && phase != prev) {
        if (prev == 9) { du32(bar, 4100, 6); xlAdmin(a, bar, 6); }
        if (prev == 10) { du32(bar, 4100, 7); du32(bar, 20, 0x464001); }
    }
    if (xlCall(DU_EPOCH, serial, now) != next || duC[32] != phase ||
        duC[39] != (next == 5 ? XL_SIZE : 0)) return __LINE__;
    if (stage && stage < 7) memcpy(u+512+32, duC+32, 512);
    if (memcmp(dualShadow, dualRam, sizeof dualRam)) return __LINE__;
    /* Simulate the two external actions only after a unique clean result.
     * These are numbers in a fixture, not accesses to PCI configuration. */
    if (next == 1 || next == 8) {
        xlCommand = next == 1 ? 0x406 : 0x402;
        xlAck = serial;
    }
    if (stage == 5) xlConsumed = 0;
    return 0;
}

static int xlNext(unsigned next, unsigned phase) {
    xlWitness();
    return xlStep(next, phase);
}

/* Cold and active: never authorize a private root, an incomplete release,
 * a split DMAR route, changed SC lifecycle, a lost wait or stale endpoint. */
static int xlMapChallenges(void) {
    uint64_t *joint = dualRam+2*512, *sc = dualRam+3*512, *xg = dualRam+12*512;
    uint8_t *table = (uint8_t *)(dualRam+41*512);
    if (xlReplace(xlT+5, 0x102400) || xlReplace(xlT+5, 0x10b400) ||
        xlReplace(duM+4, 0x10b400) || xlFlip(duD+0x508/8, 0x1000) ||
        xlFlip(duD+0x510/8, 0x1000) || xlFlip(duD+0x390/8, 1) ||
        xlFlip(duD+0x800/8, 1) || xlFlip(duD+0xc40/8, 1) ||
        xlFlip(joint+1, 1) || xlFlip(joint+2, 1) || xlFlip(joint+511, 1) ||
        xlFlip(sc+0x8ff8/8, 1) || xlFlip(xg+0x7ff8/8, 1) || xlFlip(xg+0x3008/8, 3) ||
        xlFlip(duM, 1) || xlFlip(duM+1, 1) || xlFlip(duM+2, 1) ||
        xlFlip(duM+0x18/8, UINT64_C(1)<<63) || xlFlip(duM+0x30/8, UINT64_C(1)<<32) ||
        xlFlip(duM+0x38/8, 0x80000000) || xlFlip(duM+0x80/8, 32) ||
        xlFlip(duM+0x88/8, 32) || xlFlip(duM+0x90/8, 0x800) ||
        xlFlip(duQ+12, 1) || xlFlip(duQ+512, 1) || xlFlip(xlS+24, UINT64_C(4)<<32) ||
        xlFlip(xlT+20, 4) || xlFlip(xlT+21, 4) || xlFlip(xlBar, 1) || xlFlip(xlBar+1, 1))
        return __LINE__;
    for (unsigned i = 0; i < 7; ++i) {
        uint64_t *leaf = xg+0x7000/8+i;
        if (xlFlip(leaf, 3) || xlFlip(duC+16+i, 3)) return __LINE__;
        *leaf |= 3;
        if (xlReplace(duC+16+i, *leaf)) return __LINE__; /* coherently widened access */
        *leaf = duC[16+i];
    }
    for (unsigned i = 0; i < 2; ++i) {
        unsigned rid = i ? 0x100 : 0xa3;
        dmScope(table+64+8*i, rid^1); dmSeal(table, 80);
        if (xlDeny(DU_EPOCH, xlT[17], xlT[18])) return __LINE__;
        dmScope(table+64+8*i, rid); dmSeal(table, 80);
    }
    const unsigned offsets[] = {0,8,16,24,32,128,0xf00,0xf08};
    for (unsigned i = 0; i < sizeof offsets/sizeof offsets[0]; ++i) {
        uint8_t *p = sdPayload + 0xd000 + offsets[i];
        *p ^= 1;
        if (xlDeny(DU_EPOCH, xlT[17], xlT[18])) return __LINE__;
        *p ^= 1;
    }
    return 0;
}

static int testXgLeaseMap(void) {
    if (xlSeed()) return __LINE__;
    xlWitness();
    if (xlMapChallenges() || xlFlip(duU+19, 32) || xlFlip(duU+35, 1) ||
        xlFlip(duC+511, 1) || xlFlip(xlBar+2, UINT64_C(1)<<32) ||
        xlFlip(xlBar+3, UINT64_C(1)<<32) || xlReplace(xlT+38, xgvSize-2) ||
        xlReplace(xlT+38, UINT64_MAX) || xlReplace(xlT+39, 0) || xlReplace(xlT+39, 9) ||
        xlReplace(xlT+40, 0) || xlReplace(xlT+40, 410) ||
        xlReplace(xlT+18, xlT[14]-35) || xlReplace(xlT+34, 1) ||
        xlFlip(xlT+19, 0x1000) || xlReplace(xlT+32, 255) || xlStep(1, 0)) return __LINE__;
    if (xlDeny(DU_EPOCH, xlT[17], xlT[18])) return __LINE__; /* duplicate grant */
    xlWitness();
    if (xlMapChallenges()) return __LINE__;
    /* Keep the caller's serial and clock independent of the ticket.
     * Re-reading a flipped clock as now could just supply a valid later
     * tick. The coordinated expiry/staleness checks below change both. */
    const uint64_t serial = xlT[17], now = xlT[18];
    for (unsigned i = 0; i < 56; ++i) {
        xlT[i] ^= 1;
        if (xlDeny(DU_EPOCH, serial, now)) return 1000+i;
        xlT[i] ^= 1;
    }
    for (unsigned i = 0; i < 32; ++i) if (xlFlip(duC+i, 1)) return __LINE__;
    for (unsigned i = 0; i < 8; ++i) if (xlFlip(xlT+32, 1u<<i)) return __LINE__;
    if (xlFlip(duC+95, 1) || xlReplace(duC+15, xlS[15]) ||
        xlDeny(DU_EPOCH+1, xlT[17], xlT[18]) || xlDeny(DU_EPOCH, xlT[17]+1, xlT[18]) ||
        xlReplace(xlT+18, duU[22]) || xlReplace(xlT+18, xlT[14])) return __LINE__;
    /* A matching command with an unconfirmed owner action is not completion. */
    xlT[34] = 0;
    if (xlCall(DU_EPOCH, xlT[17], xlT[18]) || duU[20] != 255) return __LINE__;
    xlT[34] = xlAck;
    return xlCall(DU_EPOCH, xlT[17], xlT[18]) || duU[20] != 255 ? __LINE__ : 0;
}

/* Corrupt and timeout branches may poison xgDrive private state only. */
static int xlDriveFault(void) {
    xlWitness();
    memcpy(dualShadow, dualRam, sizeof dualRam);
    dualShadow[(duU-dualRam)+20] = 255;
    if (xlCall(DU_EPOCH, xlT[17], xlT[18]) || duC[32] != 255 || duC[39]) return __LINE__;
    memcpy(dualShadow+(duC-dualRam)+32, duC+32, 512);
    if (memcmp(dualRam, dualShadow, sizeof dualRam) || xlCall(DU_EPOCH, xlT[17]+1, xlT[18]+1) ||
        memcmp(dualRam, dualShadow, sizeof dualRam)) return __LINE__;
    return 0;
}

static void xlComplete(unsigned qid, unsigned seq, uint64_t flip) {
    uint64_t *e = xlA + (1+2*qid)*512 + 2*seq;
    e[0] = 0;
    e[1] = ((UINT64_C(1)<<48) | ((uint64_t)(seq+1)<<32) | (qid<<16) | (seq+1)) ^ flip;
}

static int testXgLease(void) {
    if (xlSeed() || xlNext(1,0) || xlNext(2,1) || xlNext(2,1)) return __LINE__;
    memcpy(xlFork, dualRam, sizeof dualRam);
    if (xlNext(2,1) || xlDriveFault()) return __LINE__; /* third pending RDY */
    memcpy(dualRam, xlFork, sizeof dualRam);
    du32(xlBar, 28, 1);
    if (xlNext(2,2)) return __LINE__;
    for (unsigned seq = 0; seq < 5; ++seq) {
        if (!seq) { xgvController(0x10400); memcpy(xlA+4*512, xgvArena[4], 4096); }
        if (seq == 1) { xgvNamespace(1); memcpy(xlA+5*512, xgvArena[5], 4096); }
        xlComplete(0, seq, 0);
        if (xlNext(seq == 4 ? 3 : 2, seq+3)) return __LINE__;
    }
    xlWitness();
    if (xlReplace(xlT+36, 1) || xlReplace(xlT+38, 0) || xlFlip(xlT+33, 1) ||
        xlFlip(xlT+19, 0x4000) || xlFlip(xlT+32, 1) || xlFlip(duC+24, UINT64_C(4)<<32))
        return __LINE__;
    xlT[39] = 1;
    if (xlReplace(xlT+46, 512)) return __LINE__; /* different but valid shorter window */
    xlWitness();
    if (xlStep(4,8) || xlDeny(DU_EPOCH, xlT[17], xlT[18]) || xlNext(4,8)) return __LINE__;
    xlWitness();
    if (xlReplace(xlT+18, xlT[14]) || xlFlip(xlT+32, 16) || xlFlip(duM+4, 0x400) ||
        xlFlip(duQ+512, 1) || xlReplace(xlT+16, 3) || xlFlip(xlT+34, 1)) return __LINE__;
    memcpy(xlFork, dualRam, sizeof dualRam);
    const unsigned corrupt[] = {0,16,32,49};
    for (unsigned i = 0; i < sizeof corrupt/sizeof corrupt[0]; ++i) {
        xlComplete(1,0,UINT64_C(1)<<corrupt[i]);
        if (xlDriveFault()) return __LINE__;
        memcpy(dualRam, xlFork, sizeof dualRam);
    }
    memset(xlA+6*512, 0x37, XL_SIZE);
    xlComplete(1,0,0);
    if (xlNext(5,7) || duC[39] != XL_SIZE) return __LINE__;
    for (unsigned i = 0; i < XL_SIZE; ++i)
        if (((uint8_t *)(xlA+6*512))[i] != 0x37) return __LINE__;
    xlConsumed = XL_SIZE;
    xlWitness();
    if (xlReplace(xlT+35, 0) || xlReplace(xlT+35, XL_SIZE-1) || xlFlip(duC+39, 512) ||
        xlStep(6,9) || duC[39]) return __LINE__;
    xlComplete(0,5,0);
    if (xlNext(6,10)) return __LINE__;
    xlComplete(0,6,0);
    if (xlNext(6,11)) return __LINE__;
    du32(xlBar, 28, 5);
    if (xlNext(6,12)) return __LINE__;
    du32(xlBar, 28, 9);
    if (xlNext(7,13) || xlCommand != 0x406) return __LINE__;
    xlWitness();
    if (xlReplace(xlT+32, 255) || xlReplace(xlT+19, 0x20ff) || xlFlip(xlT+20, 4) ||
        xlFlip(xlBar+3, UINT64_C(12)<<32) || xlStep(8,13) || xlCommand != 0x402) return __LINE__;
    xlWitness();
    if (xlReplace(xlT+34, duU[17]) || xlReplace(xlT+19, 0x40ff) ||
        xlFlip(duC+24, UINT64_C(4)<<32) || xlReplace(xlT+18, xlT[14]) ||
        xlFlip(duM+0x18/8, UINT64_C(1)<<63) || xlStep(9,13)) return __LINE__;
    if (xlCall(DU_EPOCH, duU[21], duU[22]+1) || memcmp(dualShadow, dualRam, sizeof dualRam) ||
        duU[16] != 10 || duU[20] != 9 || duC[32] != 13 || xlS[24] != UINT64_C(0x40200311e0f))
        return __LINE__;
    return 0;
}
