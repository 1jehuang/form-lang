/* Disposable guest RAM only, after XgMediation.inc. All branches restoring
 * bytes are independent synthetic fixtures, never a live recovery path. */
extern uint64_t xgRetire(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
    __asm__("fk_6_xgRetire");
static const uint32_t xrTag = 0x935a17c2;

/* A real mediated normal close. No forged final phase, helper calls into
 * the driver, terminal probes or failed calls between close and transfer. */
static int xrClose(void) {
    if (xmSeed()) return __LINE__;
    xmSample();
    xmAuthorize(0);
    xlAck = xmSerial;
    if (xmStep(1,0) || xmNext(2,1)) return __LINE__;
    du32(xlBar, 28, 1);
    if (xmNext(2,2)) return __LINE__;
    for (unsigned i = 0; i < 5; ++i) {
        if (!i) { xgvController(0x10400); memcpy(xlA+4*512, xgvArena[4], 4096); }
        if (i == 1) { xgvNamespace(1); memcpy(xlA+5*512, xgvArena[5], 4096); }
        xlComplete(0,i,0);
        if (xmNext(i == 4 ? 3 : 2, i+3)) return __LINE__;
    }
    if (xmNext(4,8)) return __LINE__;
    memset(xlA+6*512, 0x6e, XL_SIZE);
    xlComplete(1,0,0);
    if (xmNext(5,7)) return __LINE__;
    for (unsigned i = 0; i < XL_SIZE; ++i)
        if (((uint8_t *)(xlA+6*512))[i] != 0x6e) return __LINE__;
    xlConsumed = XL_SIZE;
    if (xmNext(6,9)) return __LINE__;
    xlConsumed = 0;
    xlComplete(0,5,0);
    if (xmNext(6,10)) return __LINE__;
    xlComplete(0,6,0);
    if (xmNext(6,11)) return __LINE__;
    du32(xlBar, 28, 9);
    if (xmNext(7,13)) return __LINE__;
    xmSample();
    xmAuthorize(7);
    xlAck = xmSerial;
    if (xmStep(8,13) || xmNext(9,13) || xmCommand() != 0x402) return __LINE__;
    return 0;
}

/* Independent owner clock and phase. Only observe the command image and
 * control samples. Never derive a visibility range from a generated slot. */
static void xrWitness(unsigned phase) {
    xmSample();
    xlT[16] = 16+phase;
    xlT[17] = xmSerial;
    xlT[18] = xmTick;
    xlT[19] = !phase ? 0x100ff : phase == 1 ? 0x200ff : 0x400ff;
    xlT[34] = xmSerial-1;
    xlT[56] = xrTag;
    static const uint64_t released[] = {0x101000,4096,0x113080,128,0x114080,4};
    if (phase) memcpy(xlT+57, released, sizeof released);
    else memset(xlT+57, 0, sizeof released);
}

static uint64_t xrCall(void) {
    return xgRetire((uintptr_t)duD, (uintptr_t)duU, (uintptr_t)duM, DU_EPOCH, xmSerial, xmTick);
}

/* Only the poison latch may change. Restoring the damaged evidence must
 * not unpoison the owner. Check the complete backing again on re-entry. */
static int xrFlip(uint64_t *word, uint64_t mask) {
    uint64_t phase = duU[37];
    *word ^= mask;
    memcpy(dualShadow, dualRam, sizeof dualRam);
    dualShadow[(duU-dualRam)+37] = 255;
    if (xrCall() || memcmp(dualShadow, dualRam, sizeof dualRam)) return __LINE__;
    if (word != duU+37) *word ^= mask;
    memcpy(dualShadow, dualRam, sizeof dualRam);
    if (xrCall() || memcmp(dualShadow, dualRam, sizeof dualRam)) return __LINE__;
    duU[37] = phase;
    return 0;
}

static int xrChallenge(unsigned phase) {
    /* The initial tag is independently chosen, then sealed. */
    for (unsigned i = 0; i < 63; ++i)
        if ((phase || i != 56) && xrFlip(xlT+i, 1)) return 1000+100*phase+i;
    const unsigned state[] = {0,5,11,12,14,15,19,20,21,23,24,35,36,38,39};
    for (unsigned i = 0; i < sizeof state/sizeof *state; ++i)
        if (xrFlip(duU+state[i], 1)) return 1400+state[i];
    if (xrFlip(duU+37, 254^phase) || xrFlip(xmImage, UINT64_C(4)<<32) ||
        xrFlip(xmCap+64, 0x10406) || xrFlip(duC+32, 1) || xrFlip(duC+39, 512) ||
        xrFlip(xlBar+2, UINT64_C(0x4000)<<32) || xrFlip(xlBar+3, UINT64_C(8)<<32) ||
        xrFlip(xlT+56, xrTag) || xrFlip(xlT+56, xrTag^0xde67c0deu) ||
        xrFlip(xlT+56, UINT64_C(1)<<32) || xrFlip(xlT+19, xlT[19]^0x80ff)) return __LINE__;
    /* Original root, private source pages, cold seal and independent DMAR. */
    const unsigned pages[] = {2,3,11,12,19,27,41};
    for (unsigned i = 0; i < sizeof pages/sizeof *pages; ++i)
        if (xrFlip(dualRam+512*pages[i], 1)) return 1500+pages[i];
    if (xrFlip(dualRam+2*512+1, 1) || xrFlip(dualRam+2*512+2, 0x10c001) ||
        xrFlip(dualRam+3*512-1, 1) || xrFlip(duD+0x508/8, 1) ||
        xrFlip(duD+0x800/8, 1) || xrFlip(duD+0xc40/8, 1)) return __LINE__;
    const unsigned regs[] = {0,8,16,0x1c,0x20,0x34,0x38,0x80,0x88,0x90,0x9c,0xa0,0x410};
    for (unsigned i = 0; i < sizeof regs/sizeof *regs; ++i) {
        unsigned off = regs[i];
        if (xrFlip(duM+off/8, UINT64_C(1)<<(8*(off%8)))) return 1600+off;
    }
    for (unsigned i = 0; i < (phase ? 32u : 16u); ++i)
        if (xrFlip(duQ+i, 1)) return 3000+i;
    if (xrFlip(duQ+512, 1) || (phase && xrFlip(duQ+528, xrTag))) return __LINE__;
    return 0;
}

/* Independent byte oracle. Check the entire joint fixture including the
 * two tag neighbours, every descriptor padding word, SC and both BARs. */
static int xrStep(unsigned next) {
    uint64_t *u = dualShadow+(duU-dualRam), *q = dualShadow+(duQ-dualRam);
    uint64_t *m = dualShadow+(duM-dualRam);
    memcpy(dualShadow, dualRam, sizeof dualRam);
    u[21] = xmSerial+1;
    u[22] = xmTick;
    u[37] = next;
    if (next == 1) {
        uint64_t batch[16] = {0x11,0,0,0, 0x37,0,0,0, 0xd2,0,0,0,
                             ((uint64_t)xrTag<<32)|0x65,0x114080,0,0};
        memcpy(q+16, batch, sizeof batch);
        du32(q, 4224, 0);
        dualShadow[2*512+2] = 0;
        u[38] = xrTag;
        u[39] = 128;
    } else if (next == 2) m[0x88/8] = 256;
    else u[39] = m[0x80/8];
    if (xrCall() != next || memcmp(dualShadow, dualRam, sizeof dualRam)) return __LINE__;
    ++xmSerial;
    ++xmTick;
    return 0;
}

static int xrWalk(void) {
    uint64_t target;
    for (unsigned rid = 0; rid < 65536; ++rid) {
        unsigned did = dualWalk(rid, 0x2000000, 1, &target);
        if (rid == 0xa3 ? did != 1 || target != 0x200000 : did != 0) return __LINE__;
    }
    for (unsigned p = 0; p < 7; ++p)
        for (unsigned mode = 1; mode <= 2; ++mode)
            if (dualWalk(0x100, 0x2000000+4096*p, mode, &target)) return __LINE__;
    return 0;
}

/* Fork the first poll. Even a matching fence cannot extend the sealed
 * deadline. With a timely sample the very first observation can finish. */
static int xrFast(void) {
    uint64_t serial = xmSerial, tick = xmTick;
    memcpy(xlFork, dualRam, sizeof dualRam);
    duM[0x80/8] = 256;
    du32(duQ, 4224, xrTag);
    xmTick = 10000;
    xrWitness(2);
    if (xrFlip(xlT, 0)) return __LINE__;
    xmTick = tick;
    xrWitness(2);
    if (xrStep(10) || xrWalk() || xrCall() || memcmp(dualShadow, dualRam, sizeof dualRam))
        return __LINE__;
    xmSerial = serial;
    xmTick = tick;
    memcpy(dualRam, xlFork, sizeof dualRam);
    return 0;
}

static int testXgRetire(void) {
    int rc = xrClose();
    if (rc) return rc;
    uint8_t sc[4096];
    memcpy(sc, sdPayload+0xd000, sizeof sc);
    uint64_t target;
    if (dualWalk(0x100, 0x2000000, 1, &target) != 2 || target != 0x1000000) return __LINE__;
    /* Too little time for ten calls. Then use exactly the remaining room. */
    xmTick = 9991;
    xrWitness(0);
    if (xrFlip(xlT, 0)) return __LINE__;
    xmTick = 9990;
    xrWitness(0);
    rc = xrChallenge(0);
    if (rc) return rc;
    if (xrStep(1) || xrWalk() || xrFlip(xlT, 0)) return __LINE__; /* stale phase */
    xrWitness(1);
    rc = xrChallenge(1);
    if (rc) return rc;
    sdPayload[0xd000] ^= 1;
    if (xrFlip(xlT, 0)) return __LINE__;
    sdPayload[0xd000] ^= 1;
    if (xrStep(2) || xrFlip(xlT, 0)) return __LINE__; /* never ring twice */
    xrWitness(2);
    rc = xrChallenge(2);
    if (rc) return rc;
    if (xrFast() || xrFlip(duM+0x80/8, 128^288) || xrFlip(duM+0x80/8, 128^144)) return __LINE__;
    const unsigned heads[] = {128,160,192,224,256,256,256};
    for (unsigned i = 0; i < sizeof heads/sizeof *heads; ++i) {
        duM[0x80/8] = heads[i];
        xrWitness(i+2);
        if (i == 2 && xrFlip(duM+0x80/8, 192^128)) return __LINE__;
        if (xrStep(i+3)) return __LINE__;
    }
    xrWitness(9);
    if (xmTick != 9999 || duU[39] != 256 || xrFlip(duQ+528, 0xde67c0de)) return __LINE__;
    /* At the tail, the eighth zero is fatal. Late hardware completion
     * cannot revive it. A separate timely branch can still fence at nine. */
    memcpy(xlFork, dualRam, sizeof dualRam);
    memcpy(dualShadow, dualRam, sizeof dualRam);
    dualShadow[(duU-dualRam)+37] = 255;
    if (xrCall() || memcmp(dualShadow, dualRam, sizeof dualRam)) return __LINE__;
    du32(duQ, 4224, xrTag);
    memcpy(dualShadow, dualRam, sizeof dualRam);
    if (xrCall() || memcmp(dualShadow, dualRam, sizeof dualRam)) return __LINE__;
    memcpy(dualRam, xlFork, sizeof dualRam);
    du32(duQ, 4224, xrTag);
    if (xrFlip(duM+0x34/8, UINT64_C(1)<<32) || xrFlip(duM+0x88/8, 256^128) ||
        xrFlip(duM+0x1c/8, UINT64_C(0x80000000)<<32) || xrFlip(duQ+528, 1)) return __LINE__;
    if (xrStep(10) || xrWalk() || xrCall() || xmCall() || xlCall(DU_EPOCH, xmSerial, xmTick) ||
        memcmp(dualShadow, dualRam, sizeof dualRam) || memcmp(sc, sdPayload+0xd000, sizeof sc))
        return __LINE__;
    return 0;
}
