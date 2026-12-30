/* Disposable guest only. Include after DualRoot.inc. No hardware access:
 * all registers, both BARs, queue and status are ordinary private RAM.
 * Every refusal probe forks a synthetic world, never a live transaction. */
extern uint64_t dualUnit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
    __asm__("fk_6_dualUnit");

static uint64_t *duD, *duU, *duC, *duM, *duQ;
enum { DU_EPOCH = 7 };

static void du32(uint64_t *base, unsigned off, uint32_t value) {
    memcpy((uint8_t *)base + off, &value, 4);
}

static void duWitness(void) {
    uint64_t phase = duU[16];
    duC[16] = phase;
    duC[17] = duU[17];
    duC[18] = duU[18] + 1;
    duC[19] = !phase ? 0x4ff : phase < 8 ? 0x5ff : 0x7ff;
    if (phase) {
        duC[28] = duC[7];
        duC[29] = 128;
        duC[30] = duC[7] + 4096;
        duC[31] = 4;
    }
}

static int duSeed(void) {
    uint64_t *d = dualSeed(DU_EPOCH);
    uint64_t rt = dualReleased(d, DU_EPOCH);
    if (!rt || rt != (d[0xa0/8] | 0x400)) return __LINE__;
    duD = d;
    duU = (uint64_t *)(uintptr_t)d[0x188/8];
    duC = duU + 512;
    duM = (uint64_t *)(uintptr_t)d[0x158/8];
    duQ = (uint64_t *)(uintptr_t)d[0x170/8];
    memset(duQ, 0xa5, 8192);
    duM[0] = 0x71;
    duM[1] = UINT64_C(0xe9de008cee690402);
    duM[2] = UINT64_C(0x12c89804f0efda);
    du32(duM, 0x38, 0x80000000);
    du32(duM, 0xa0, 0x80000000);
    const uint64_t grant[32] = {
        DU_EPOCH, (uintptr_t)d, (uintptr_t)duU, (uintptr_t)duM, d[0x160/8], rt,
        (uintptr_t)duQ, d[0x178/8], 8192, d[0x1a0/8], d[0x1b0/8], 0xa3, 0x100,
        0x12000, 10000, 0xde67c0de, 0, 0, 0, 0, 0x402, 0x402,
        d[0xa0/8], 4096, d[0xb8/8], 0x9000, d[0xd0/8], 0x8000, 0, 0, 0, 0
    };
    memcpy(duC, grant, sizeof grant);
    duWitness();
    return 0;
}

/* Allow precisely the listed byte changes in the entire joint fixture,
 * including both guard pages, BARs, control, both domains and ticket. */
static int duStep(uint64_t expect, uint64_t now) {
    uint64_t phase = duU[16];
    uint64_t *m = dualShadow + (duM - dualRam), *q = dualShadow + (duQ - dualRam);
    uint64_t *u = dualShadow + (duU - dualRam);
    memcpy(dualShadow, dualRam, sizeof dualRam);
    if (expect) {
        if (expect != phase) switch (phase) {
        case 0:
            memcpy(u, duC, 128);
            memset(q, 0, 128);
            q[0] = 1 | (1 << 4);
            q[4] = 7 | (3 << 4);
            q[8] = 2 | (1 << 4) | (3 << 6);
            q[12] = 5 | (1 << 5) | (1 << 6) | (duC[15] << 32);
            q[13] = duC[7] + 4096;
            du32(q, 4096, 0);
            break;
        case 1: m[0x88/8] = 0; break;
        case 2: m[0x90/8] = duC[7] | (1 << 11); break;
        case 3: du32(m, 0x18, 1 << 26); break;
        case 4: m[0x20/8] = duD[0xa0/8] | (1 << 10); break;
        case 5: du32(m, 0x18, (1 << 26) | (1 << 30)); break;
        case 6: m[0x88/8] = 4 * 32; break;
        case 7: break;
        case 8: du32(m, 0x18, (1 << 26) | (1u << 31)); break;
        case 9: break;
        default: return __LINE__;
        }
        u[16] = expect;
        u[17]++;
        u[18] = now;
        u[19] = m[0x80/8];
    } else if (phase && phase < 10) u[16] = 11;
    uint64_t result = dualUnit((uintptr_t)duD, (uintptr_t)duU, (uintptr_t)duM,
                               DU_EPOCH, duU[17], now);
    if (result != expect || memcmp(dualShadow, dualRam, sizeof dualRam)) return __LINE__;
    return 0;
}

/* A current active error must latch 11 and re-entry must have no effect.
 * Restore only our independent synthetic branch point after each probe. */
static int duRefuse(uint64_t now) {
    uint64_t phase = duU[16];
    if (duStep(0, now)) return __LINE__;
    if (phase && (duU[16] != 11 || duStep(0, now + 1))) return __LINE__;
    duU[16] = phase;
    return 0;
}

static int duReplace(uint64_t *p, uint64_t wrong) {
    uint64_t old = *p;
    if (old == wrong) return __LINE__;
    *p = wrong;
    int error = duRefuse(duU[18] + 1);
    *p = old;
    return error;
}

static int duFlip(uint64_t *p, uint64_t bits) { return duReplace(p, *p ^ bits); }

static int duCold(void) {
    uint64_t d = (uintptr_t)duD, u = (uintptr_t)duU, m = (uintptr_t)duM;
    memcpy(dualShadow, dualRam, sizeof dualRam);
    if (dualUnit(0,u,m,DU_EPOCH,0,1) || dualUnit(d+1,u,m,DU_EPOCH,0,1) ||
        dualUnit(d,u+8,m,DU_EPOCH,0,1) || dualUnit(d,u,m+8,DU_EPOCH,0,1) ||
        dualUnit(d,d,m,DU_EPOCH,0,1) || dualUnit(d,u,u+4096,DU_EPOCH,0,1) ||
        dualUnit(d,u,d,DU_EPOCH,0,1) || dualUnit(d,u,m,0,0,1) ||
        dualUnit(d,u,m,DU_EPOCH,1,1) || memcmp(dualShadow,dualRam,sizeof dualRam)) return __LINE__;
    /* Every fixed ticket field except the free expiry and nonzero tag. */
    for (unsigned i = 0; i < 32; ++i)
        if (i != 14 && i != 15 && duFlip(duC + i, 1)) return __LINE__;
    if (duReplace(duC+14, 1) || duReplace(duC+15, 0) || duReplace(duC+15, UINT64_C(1)<<32) ||
        duReplace(duC+5, duD[0xb8/8] | 0x400) || duReplace(duC+5, duD[0xd0/8] | 0x400) ||
        duReplace(duC+24, duC[26]) || duReplace(duC+26, duC[24]) ||
        duFlip(duD+0x500/8, 1) || duFlip(duD+0x508/8, 1) || duFlip(duD+0x510/8, 4096) ||
        duFlip(duU+19, 32) || duFlip(duU+13, 1)) return __LINE__;
    /* Still a valid, checksummed table, but only one of the two routes. */
    uint8_t *table = (uint8_t *)(uintptr_t)duC[9];
    for (unsigned i = 0; i < 2; ++i) {
        unsigned rid = i ? 0x100 : 0xa3, other = i ? 0xa3 : 0x100;
        dmScope(table+64+8*i, rid ^ 1);
        dmSeal(table, 80);
        if (dmSelect((uintptr_t)table, 80, rid) || dmSelect((uintptr_t)table, 80, other) != duC[4] ||
            duRefuse(1)) return __LINE__;
        dmScope(table+64+8*i, rid);
        dmSeal(table, 80);
    }
    if (duFlip(duM+0x28/8, UINT64_C(1)<<63) || duFlip(duM+0xef8/8, UINT64_C(1)<<63) ||
        duFlip(duM+0x20/8, 0x400) || duFlip(duM+0x80/8, 32) || duFlip(duM+0x88/8, 32) ||
        duFlip(duM+0x90/8, 1)) return __LINE__;
    return 0;
}

static int duChallenge(unsigned phase) {
    /* Neither a previous authorization nor either single-device witness.
     * Recheck table contents even after SRTP and on the TES observation. */
    uint64_t *joint = (uint64_t *)(uintptr_t)duD[0x98/8];
    uint64_t *sc = (uint64_t *)(uintptr_t)duD[0xb0/8];
    uint64_t *xg = (uint64_t *)(uintptr_t)duD[0xc8/8];
    if (duFlip(duC+19, 0x400) || duFlip(duC+19, 0x100) || duFlip(duC+19, 0x200) ||
        duFlip(duC+20, 4) || duFlip(duC+21, 4) || duFlip(duD+0x510/8, 0x1000) ||
        duFlip(joint+1, 1) || duFlip(joint+2, 1) || duFlip(sc+0x8ff8/8, 1) ||
        duFlip(xg+0x7ff8/8, 1) || duFlip(duM+0x30/8, UINT64_C(0x10)<<32) ||
        duFlip(duM+0x18/8, UINT64_C(0x02000000)<<32)) return __LINE__;
    if (phase && (duFlip(duC+29, 32) || duFlip(duC+30, 8) || duFlip(duC+31, 4))) return __LINE__;
    if (phase == 3 && (duFlip(duM+0x90/8, 0x800) || duFlip(duM+0x28/8, UINT64_C(1)<<63)))
        return __LINE__;
    if (phase == 5 && (duReplace(duM+0x20/8, duD[0xb8/8] | 0x400) ||
                       duReplace(duM+0x20/8, duD[0xd0/8] | 0x400))) return __LINE__;
    if (phase == 6) {
        for (unsigned i = 0; i < 16; ++i) if (duFlip(duQ+i, 1)) return __LINE__;
        if (duFlip(duQ+512, 1) || duFlip(duM+0x88/8, 32)) return __LINE__;
    }
    if (phase == 8) {
        for (unsigned i = 0; i < 16; ++i) if (duFlip(duC+i, 1)) return __LINE__;
        for (unsigned i = 22; i < 32; ++i) if (duFlip(duC+i, 1)) return __LINE__;
        if (duFlip(duM, 1) || duFlip(duM+1, 1) || duFlip(duM+2, 1) ||
            duFlip(duM+0x410/8, 1) || duFlip(duM+0x38/8, 0x80000000) ||
            duFlip(duM+0x98/8, UINT64_C(1)<<32) || duFlip(duM+0xa0/8, 0x40000000) ||
            duFlip(duM+0x20/8, 0x400) || duFlip(duM+0x90/8, 1) ||
            duFlip(duM+0x88/8, 32) || duFlip(duM+0x80/8, 32) || duFlip(duQ+512, 1)) return __LINE__;
        uint64_t tick = duC[18];
        duC[18] = duU[18];
        if (duRefuse(duU[18])) return __LINE__;
        duC[18] = duC[14];
        if (duRefuse(duC[14])) return __LINE__;
        duC[18] = tick;
    }
    return 0;
}

static int testDualUnit(void) {
    if (duSeed() || duCold()) return __LINE__;
    for (unsigned phase = 0; phase < 10; ++phase) {
        duWitness();
        if (duU[16] != phase || duChallenge(phase)) return __LINE__;
        if (phase == 4 || phase == 6 || phase == 9) {
            /* Hold while the command is outstanding. No GCMD replay. */
            du32(duM, 0x18, 0xaaaaaaaa);
            if (duStep(phase, duC[18])) return __LINE__;
            du32(duM, 0x1c, phase == 4 ? 0x04000000 : phase == 6 ? 0x44000000 : 0xc4000000);
            duWitness();
            if (duFlip(duD+0x508/8, 0x1000) || duFlip(duC+21, 4)) return __LINE__;
        }
        if (phase == 7) {
            if (duFlip(duM+0x80/8, 16) || duFlip(duM+0x80/8, 160)) return __LINE__;
            du32(duQ, 4096, (uint32_t)duC[15]);
            if (duRefuse(duC[18])) return __LINE__; /* early SW */
            du32(duQ, 4096, 0);
            for (unsigned head = 0; head <= 128; head += 32) {
                duM[0x80/8] = head;
                if (duStep(7, duC[18])) return __LINE__; /* IQH alone is insufficient */
                duWitness();
            }
            if (duReplace(duM+0x80/8, 96) || duFlip(duQ+512, 1)) return __LINE__;
            du32(duQ, 4096, (uint32_t)duC[15]);
        }
        if (duStep(phase+1, duC[18])) return __LINE__;
        if (dualUnit((uintptr_t)duD,(uintptr_t)duU,(uintptr_t)duM,DU_EPOCH,duU[17]-1,duU[18]) ||
            dualUnit((uintptr_t)duD,(uintptr_t)duU,(uintptr_t)duM,DU_EPOCH+1,duU[17],duU[18]+1) ||
            memcmp(dualShadow, dualRam, sizeof dualRam)) return __LINE__;
    }
    duWitness();
    if (duStep(0, duC[18])) return __LINE__; /* terminal */
    /* Independent pending-QIE world at the final available poll credit. */
    if (duSeed()) return __LINE__;
    for (unsigned i = 1; i <= 4; ++i) {
        duWitness();
        if (duStep(i, duC[18])) return __LINE__;
    }
    duU[17] = 4095;
    duWitness();
    if (duStep(4, duC[18])) return __LINE__;
    duWitness();
    if (duRefuse(duC[18])) return __LINE__;
    return 0;
}
