/* Private guest RAM only, after XgLease.inc. Branches that damage or
 * restore evidence are separate synthetic worlds, never a live retry.
 * Do not call the bare lease or any internal mediation helper here. */
extern uint64_t xgMediate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
    __asm__("fk_6_xgMediate");

static uint64_t *xmImage, *xmCap, xmSerial, xmTick;
static const uint64_t xmStatus = UINT64_C(0x0210000000000000);

static uint64_t xmCall(void) {
    return xgMediate((uintptr_t)duD, (uintptr_t)duU, (uintptr_t)duM, DU_EPOCH, xmSerial, xmTick);
}

/* Synthetic issuer. Neither the lease ticket nor the current header is
 * copied into a capability. The owner maintains its own clock and credits. */
static void xmScope(uint64_t *out, unsigned stage) {
    const uint64_t scope[28] = {
        DU_EPOCH, (uintptr_t)duD, (uintptr_t)duU, (uintptr_t)duM, 0xfed92000, 0x101400,
        (uintptr_t)duQ, 0x113000, 8192, (uintptr_t)(dualRam+41*512), 80, 0xa3, 0x100,
        0x12000, 10000, 0xde67c0de, stage, xmSerial, xmTick, stage ? 0x40ff : 0x10ff,
        0x402, stage ? 0x406 : 0x402, 0x101000, 4096, 0x102000, 0x9000, 0x10b000, 0x8000
    };
    memcpy(out, scope, sizeof scope);
}

static void xmAuthorize(unsigned stage) {
    const uint64_t tail[37] = {
        0x113000, 128, 0x114000, 4, 0, stage ? 13 : 0, stage ? 10 : 0, 0,
        2, 1, xgvSize-XL_BLOCKS, XL_BLOCKS, XL_BUDGET, xgvCap, 0x10400,
        0x2006000, (uintptr_t)(xlA+6*512), 0x1006000, XL_SIZE, (uintptr_t)duC,
        UINT64_C(0x402e4408086), 0x02800001, 0x9c400004, 0, 0, UINT64_C(0x4110808600000000), 0, 0,
        xmStatus | (stage ? UINT64_C(0x40600311e0f) : UINT64_C(0x40200311e0f)), 0x01080201,
        0x9c200004, 0, 0, UINT64_C(0x017f1e0f00000000), 0, 0, stage ? 0x20402 : 0x10406
    };
    xmScope(xmCap, stage);
    memcpy(xmCap+28, tail, sizeof tail);
}

/* Put nonzero canaries in both status bytes BEFORE the real joint seal.
 * Drive the real dualUnit path and demonstrate that TES alone is not 10. */
static int xmSeed(void) {
    duD = dualSeed(DU_EPOCH);
    xlS = (uint64_t *)(uintptr_t)duD[0x110/8];
    xlS[24] |= xmStatus;
    if (dualReleased(duD, DU_EPOCH) != 0x101400) return __LINE__;
    duU = (uint64_t *)(uintptr_t)duD[0x188/8];
    duC = duU+512;
    duM = (uint64_t *)(uintptr_t)duD[0x158/8];
    duQ = (uint64_t *)(uintptr_t)duD[0x170/8];
    memset(duQ, 0xa5, 8192);
    duM[0] = 0x71;
    duM[1] = UINT64_C(0xe9de008cee690402);
    duM[2] = UINT64_C(0x12c89804f0efda);
    du32(duM, 0x38, 0x80000000);
    du32(duM, 0xa0, 0x80000000);
    xmSerial = xmTick = 0;
    xmScope(duC, 0);
    for (unsigned i = 0; i < 10; ++i) {
        duWitness();
        if (i == 4) du32(duM, 0x1c, 0x04000000);
        if (i == 6) du32(duM, 0x1c, 0x44000000);
        if (i == 7) { duM[0x80/8] = 128; du32(duQ, 4096, (uint32_t)duC[15]); }
        if (i == 9) {
            du32(duM, 0x1c, 0xc4000000);
            memcpy(dualShadow, dualRam, sizeof dualRam);
            if (xmCall() || memcmp(dualRam, dualShadow, sizeof dualRam)) return __LINE__;
        }
        if (duStep(i+1, duC[18])) return __LINE__;
    }
    if (duU[16] != 10 || duU[17] != 10 || duU[18] != 10 || duU[36]) return __LINE__;
    memset(duC, 0, 4096);
    xlT = duU+128;
    xlA = (uint64_t *)(uintptr_t)duD[0xf8/8];
    xlBar = (uint64_t *)(uintptr_t)duD[0x140/8];
    xlBar[0] = xgvCap;
    xlBar[1] = 0x10400;
    memset(xlA, 0x5c, 0x7000);
    xlAck = xlConsumed = 0;
    xmImage = duU+64;
    xmCap = duU+192;
    memcpy(xmImage, xlS+24, 64); /* once, before the first request */
    xmSerial = 10;
    xmTick = 11;
    return 0;
}

static uint64_t xmCommand(void) { return (xmImage[0] >> 32) & 0xffff; }

static void xmSample(void) {
    xlCommand = xmCommand(); /* actual image, never an expected transition */
    xlWitness();
    duC[24] |= xmStatus;
    memset(xmCap, 0, 520);
}

/* No image change on refusal. The entire joint fixture may differ only
 * in quarantine latches. Include a second inert call after every 0. */
static int xmDeny(int reachedLease) {
    uint64_t stage = duU[20], mirror = duU[36];
    uint64_t *u = dualShadow+(duU-dualRam);
    memcpy(dualShadow, dualRam, sizeof dualRam);
    u[36] = 255;
    if (reachedLease) u[20] = 255;
    if (xmCall() || memcmp(dualShadow, dualRam, sizeof dualRam) ||
        xmCall() || memcmp(u, duU, 8192)) return __LINE__;
    duU[20] = stage;
    duU[36] = mirror;
    return 0;
}

static int xmFlip(uint64_t *word, uint64_t mask, int reachedLease) {
    *word ^= mask;
    int failed = xmDeny(reachedLease);
    *word ^= mask;
    return failed;
}

static int xmChallenge(unsigned stage) {
    /* Each independent word. Damage both command and status bytes one
     * at a time, plus identity, class, type, BAR, subsystem and padding. */
    for (unsigned i = 0; i < 65; ++i) if (xmFlip(xmCap+i, 1, 0)) return 1000+i;
    const unsigned bytes[] = {0,3,4,5,6,7,8,14,16,44,63};
    for (unsigned i = 0; i < sizeof bytes/sizeof *bytes; ++i) {
        unsigned b = bytes[i];
        if (xmFlip(xmImage+b/8, UINT64_C(1) << (8*(b%8)), 0)) return 1100+b;
    }
    if (xmFlip(duU+36, 254^stage, 0) || xmFlip(duU+36, 1, 0) ||
        xmFlip(xlT+48, UINT64_C(4)<<32, 0) || xmFlip(xlT+38, 1, 0) ||
        xmFlip(xlBar+3, UINT64_C(1)<<32, 1)) return __LINE__;
    /* Both witnesses agree on the wrong joint tuple, time or request.
     * On revoke also offer a different valid LBA, denied by the seal. */
    const unsigned fields[] = {0,5,11,12,14,16,17,18,19,20,21,36,43,44,45,46,47};
    for (unsigned i = 0; i < sizeof fields/sizeof *fields; ++i) {
        unsigned k = fields[i];
        xmCap[k] ^= 1;
        if (xmFlip(xlT+k, 1, 1)) return 1200+k;
        xmCap[k] ^= 1;
    }
    if (stage) {
        --xmCap[38]; --xlT[38];
        if (xmDeny(1)) return __LINE__;
        ++xmCap[38]; ++xlT[38];
    }
    /* Simultaneously substitute all three header copies. Even coherent
     * BME and status lies cannot override stage or sealed input. */
    const unsigned bits[] = {0,34,48,56};
    for (unsigned i = 0; i < sizeof bits/sizeof *bits; ++i) {
        uint64_t mask = UINT64_C(1)<<bits[i];
        duC[24] ^= mask; xmCap[56] ^= mask;
        if (bits[i] == 34) { xlT[21] ^= 4; xmCap[21] ^= 4; }
        if (xmFlip(xmImage, mask, bits[i] != 0)) return 1300+bits[i];
        if (bits[i] == 34) { xlT[21] ^= 4; xmCap[21] ^= 4; }
        duC[24] ^= mask; xmCap[56] ^= mask;
    }
    /* Removing the fault cannot unpoison a request. */
    memcpy(xlFork, dualRam, sizeof dualRam);
    xmCap[64] = 0;
    if (xmCall() || duU[36] != 255) return __LINE__;
    xmCap[64] = stage ? 0x20402 : 0x10406;
    if (xmCall() || duU[36] != 255) return __LINE__;
    duU[36] = stage;
    return memcmp(xlFork, dualRam, sizeof dualRam) ? __LINE__ : 0;
}

/* The old observer checks every transport action. Check the entire joint
 * fixture here excluding only the active drive's private state, BAR and
 * arena during actual transport. No exclusions on either image change. */
static int xmStep(unsigned next, unsigned phase) {
    uint64_t stage = duU[20], *u = dualShadow+(duU-dualRam);
    memcpy(dualShadow, dualRam, sizeof dualRam);
    u[20] = u[36] = next;
    u[21] = xmSerial+1; u[22] = xmTick; u[23] = phase;
    if (!stage) memcpy(u+24, xlT+36, 96);
    if (next == 1 || next == 8) u[64] ^= UINT64_C(4)<<32; /* expected shadow only */
    if (xmCall() != next || duC[32] != phase || duC[39] != (next == 5 ? XL_SIZE : 0) ||
        xmCommand() != (next < 8 ? 0x406 : 0x402)) return __LINE__;
    if (stage && stage < 7) {
        memcpy(u+512+32, duC+32, 512);
        memcpy(dualShadow+(xlA-dualRam), xlA, 0x7000);
        memcpy(dualShadow+(xlBar-dualRam), xlBar, 0x4000);
    }
    if (memcmp(dualShadow, dualRam, sizeof dualRam)) return __LINE__;
    ++xmSerial; ++xmTick;
    return 0;
}

static int xmNext(unsigned next, unsigned phase) { xmSample(); return xmStep(next, phase); }

static int testXgMediation(void) {
    if (xmSeed()) return __LINE__;
    xmSample();
    if (xmDeny(0)) return __LINE__; /* a valid lease alone is insufficient */
    xmAuthorize(0);
    uint64_t grant[65], enable = xmSerial;
    memcpy(grant, xmCap, sizeof grant);
    int rc = xmChallenge(0);
    if (rc) return rc;
    if (xmStep(1,0) || xmDeny(0)) return __LINE__; /* stale input, no repeat */
    xmSample();
    if (xmDeny(1)) return __LINE__; /* exact new image, no on-ack */
    xlAck = enable;
    xmSample();
    memcpy(xmCap, grant, sizeof grant);
    if (xmDeny(0) || xmNext(2,1) || xmNext(2,1)) return __LINE__;
    du32(xlBar, 28, 1);
    if (xmNext(2,2)) return __LINE__;
    for (unsigned i = 0; i < 5; ++i) {
        if (!i) { xgvController(0x10400); memcpy(xlA+4*512, xgvArena[4], 4096); }
        if (i == 1) { xgvNamespace(1); memcpy(xlA+5*512, xgvArena[5], 4096); }
        xlComplete(0,i,0);
        if (xmNext(i == 4 ? 3 : 2, i+3)) return __LINE__;
    }
    xmSample();
    if (xmFlip(xlT+32, 1, 1) || xmFlip(xmImage, UINT64_C(4)<<32, 0) ||
        xmStep(4,8) || xmNext(4,8)) return __LINE__;
    const uint64_t read[8] = {UINT64_C(0x100010002),0,0,0x2006000,0,xgvSize-XL_BLOCKS,XL_BLOCKS-1,0};
    if (memcmp(xlA+2*512, read, sizeof read)) return __LINE__;
    memset(xlA+6*512, 0x37, XL_SIZE);
    xlComplete(1,0,0);
    if (xmNext(5,7)) return __LINE__;
    for (unsigned i = 0; i < XL_SIZE; ++i)
        if (((uint8_t *)(xlA+6*512))[i] != 0x37) return __LINE__;
    xmSample();
    if (xmDeny(1)) return __LINE__; /* missing consumption acknowledgement */
    xlConsumed = XL_SIZE;
    if (xmNext(6,9)) return __LINE__;
    xlConsumed = 0;
    xlComplete(0,5,0);
    if (xmNext(6,10)) return __LINE__;
    xlComplete(0,6,0);
    if (xmNext(6,11)) return __LINE__;
    du32(xlBar, 28, 5);
    if (xmNext(6,12)) return __LINE__;
    du32(xlBar, 28, 9);
    if (xmNext(7,13)) return __LINE__;
    xmSample();
    memcpy(xmCap, grant, sizeof grant);
    if (xmDeny(0)) return __LINE__;
    xmAuthorize(7);
    rc = xmChallenge(7);
    if (rc) return rc+500;
    uint64_t disable = xmSerial;
    if (xmStep(8,13) || xmDeny(0)) return __LINE__;
    xmSample();
    if (xmDeny(1)) return __LINE__; /* exact off image, stale on-ack */
    xlAck = disable;
    if (xmNext(9,13) || xmCall() || memcmp(dualShadow, dualRam, sizeof dualRam) ||
        duU[16] != 10 || duU[20] != 9 || duU[36] != 9 || memcmp(xmImage, xlS+24, 64))
        return __LINE__;
    return 0;
}
