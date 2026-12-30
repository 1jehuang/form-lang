/* Disposable guest RAM only. Include after Dmar.inc and Vtd.inc. Test the
   compiled port, not a driver reimplementation or a real register mapping. */
extern uint64_t vtPortOpen(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_vtPortOpen");
extern uint64_t vtPort(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_vtPort");

enum { VP_MAP = VT_WORDS, VP_PHASE, VP_ROOT, VP_OWNER, VP_FUEL, VP_BIND, VP_BASE, VP_WORDS };
static uint8_t vpTable[120];
static uint64_t vpLease[VP_WORDS+2];
static uint64_t *const vpS = vpLease+1;
static _Alignas(4096) uint32_t vpSpace[3][1024];
static uint32_t vpExpect[3][1024];
static uint32_t *const vpReg = vpSpace[1];

static void vpInit(void) {
    dmTable(vpTable);
    vpTable[37] = 0;
    dmSeal(vpTable,sizeof vpTable);
    uint64_t seed[VP_WORDS] = {
        0xfed90000,0x10,UINT64_C(0xc0000022660202),0xf01,0,0,0x021b,91,(uintptr_t)vtRam[1],
        0x100000,0x5000,0x105000,0x7000,(uintptr_t)vpReg
    };
    memset(vpLease,0x77,sizeof vpLease);
    memcpy(vpS,seed,sizeof seed);
    memset(vtRam,0xa5,sizeof vtRam);
    memset(vpSpace,0x5a,sizeof vpSpace);
    vpReg[0] = 0x10;
    memcpy(vpReg+2,seed+VT_CAP,16);
    vpReg[0x1c/4] = vpReg[0x20/4] = vpReg[0x24/4] = 0;
    /* Undefined WO bits and pre-request actual granularities are not status. */
    vpReg[0x28/4] = 0x42db0000;
    vpReg[0x2c/4] = 0x18000003;
    vpReg[0x34/4] = 0;
    vpReg[0x38/4] = 0x80000000;
    vpReg[0xfc/4] = 0x06000000;
    /* The IOTLB low half, IVA, GCMD and both guard pages retain canaries. */
}

/* The exact MMIO image and all six private cursor words are checked even
   for rejected opens. The old domain image must survive any rejection. */
static int vpOpen(unsigned bytes, unsigned want) {
    uint64_t saved[VP_WORDS+2];
    memcpy(saved,vpLease,sizeof saved);
    memcpy(vpExpect,vpSpace,sizeof vpExpect);
    memcpy(vtExpect,vtRam,sizeof vtExpect);
    if (vtPortOpen((uintptr_t)vpTable,sizeof vpTable,0x21b,(uintptr_t)vpS,bytes,91) != want)
        return __LINE__;
    if (want) {
        uint64_t sealed[] = {1,0x100000,91,64,(uintptr_t)vpReg,0xfed90000};
        memcpy(saved+1+VP_PHASE,sealed,sizeof sealed);
        if (vtImage(vpS)) return __LINE__;
    }
    return memcmp(vpExpect,vpSpace,sizeof vpSpace) || memcmp(saved,vpLease,sizeof saved) ||
           memcmp(vtRam,vtExpect,sizeof vtRam);
}

/* Only this test harness supplies acknowledgements, between calls. */
static void vpAck(unsigned phase) {
    if (phase == 3) vpReg[0x1c/4] = 0x40000000;
    if (phase == 4) {
        vpReg[0x28/4] = 0x52340000;
        vpReg[0x2c/4] = 0x28000003;
    }
    if (phase == 5) vpReg[0xfc/4] = 0x12030000;
    if (phase == 6) vpReg[0x1c/4] = 0xc0000000;
}

/* Check every byte against the expected single store (or no store).
   Stalls may only consume a credit. Refusal must never issue a command. */
static int vpCall(unsigned rc, unsigned after, unsigned rights, unsigned span, unsigned epoch) {
    uint64_t saved[VP_WORDS+2];
    memcpy(saved,vpLease,sizeof saved);
    memcpy(vpExpect,vpSpace,sizeof vpExpect);
    saved[1+VP_PHASE] = after;
    if (rc == 1 && after == vpS[VP_PHASE]) {
        --saved[1+VP_FUEL];
    } else if (rc == 1) {
        uint32_t *r = vpExpect[1];
        switch (after) {
        case 2: r[0x20/4] = 0x100000; r[0x24/4] = 0; break;
        case 3: r[0x18/4] = 0x40000000; break;
        case 4: r[0x28/4] = 0; r[0x2c/4] = 0xa0000000; break;
        case 5: r[0xfc/4] = 0x90030000; break;
        case 6: r[0x18/4] = 0x80000000; break;
        default: return __LINE__;
        }
    }
    if (vtPort((uintptr_t)vpS,160,epoch,rights,(uintptr_t)vpReg,span) != rc) return __LINE__;
    return memcmp(vpExpect,vpSpace,sizeof vpSpace) || memcmp(saved,vpLease,sizeof saved) ||
           memcmp(vtRam,vtExpect,sizeof vtRam);
}

static int vpPoll(unsigned rc, unsigned after) {
    return vpCall(rc,after,127,4096,91);
}

static int vpThrough(unsigned phase) {
    vpInit();
    if (vpOpen(160,1)) return __LINE__;
    for (unsigned i = 1; i < phase; ++i) {
        vpAck(i);
        if (vpPoll(1,i+1)) return __LINE__;
    }
    return 0;
}

static int testVtdPort(void) {
    /* Staged-domain checks are mandatory, including SC exclusion. */
    static const uint64_t invalid[][2] = {
        {VT_UNIT,0xfed91000}, {VT_RID,0}, {VT_EPOCH,90}, {VT_GSTS,1}, {VT_FSTS,2},
        {VT_VERSION,0x71}, {VT_ECAP,0xf00}, {VT_ECAP,0x1001}, {VT_ECAP,0xf03},
        {VT_ECAP,UINT64_C(0x80000000f01)}, {VT_DMA,0x104000}, {VT_OUT,0},
        {VP_MAP,0}, {VP_MAP,0x1001}, {VP_MAP,UINT64_MAX-4095},
        {VP_PHASE,1}, {VP_ROOT,1}, {VP_OWNER,1}, {VP_FUEL,1}, {VP_BIND,1}, {VP_BASE,1}
    };
    for (unsigned i = 0; i < sizeof invalid/sizeof invalid[0]; ++i) {
        vpInit();
        vpS[invalid[i][0]] = invalid[i][1];
        if (vpOpen(160,0)) return __LINE__;
    }
    static const unsigned flip[] = {4,5,6,9,22,24,40,54,55,61};
    for (unsigned i = 0; i < sizeof flip/sizeof flip[0]; ++i) {
        vpInit();
        vpS[VT_CAP] ^= UINT64_C(1) << flip[i];
        if (vpOpen(160,0)) return __LINE__;
    }
    vpInit();
    vpS[VT_VERSION] = 0x71;
    vpS[VT_CAP] = UINT64_C(0xe9de008cee690402);
    vpS[VT_ECAP] = UINT64_C(0x12c89804f0efda);
    if (vpOpen(160,0)) return __LINE__;
    vpInit();
    vpS[VP_MAP] = (uintptr_t)vtRam[5];
    if (vpOpen(160,0)) return __LINE__;
    vpInit();
    vpS[VP_MAP] = (uintptr_t)vpTable & ~(uintptr_t)4095;
    if (vpOpen(160,0)) return __LINE__;
    vpInit();
    vpS[VP_MAP] = (uintptr_t)vpS & ~(uintptr_t)4095;
    if (vpOpen(160,0)) return __LINE__;
    vpInit();
    if (vpOpen(159,0) || vpOpen(161,0)) return __LINE__;
    vpTable[9] ^= 1;
    if (vpOpen(160,0)) return __LINE__;
    vpTable[36] = 39;
    dmSeal(vpTable,sizeof vpTable);
    if (vpOpen(160,0)) return __LINE__;
    vpTable[36] = 38;
    vpTable[37] = 1;
    dmSeal(vpTable,sizeof vpTable);
    if (vpOpen(160,0)) return __LINE__;

    /* No phase may advance without every live grant. Stale invocations
       stay quiet, active faults latch terminal 8 without clearing FSTS. */
    for (unsigned i = 0; i < 8; ++i) {
        if (vpThrough(2) || vpCall(0,8,127 ^ (1u << i),4096,91) || vpPoll(0,8)) return __LINE__;
    }
    if (vpThrough(3) || vpCall(0,8,127,4095,91)) return __LINE__;
    if (vpThrough(6) || vpCall(0,8,127,4097,91)) return __LINE__;
    if (vpThrough(5) || vpCall(0,8,63,4096,91)) return __LINE__;
    if (vpThrough(3) || vpCall(0,3,127,4096,90)) return __LINE__;
    if (vpThrough(3) || vpCall(0,3,127,4096,0)) return __LINE__;
    if (vpThrough(5)) return __LINE__;
    vpS[VP_FUEL] = 0;
    if (vpPoll(0,8)) return __LINE__;
    if (vpThrough(1)) return __LINE__;
    uint64_t saved[VP_WORDS+2];
    memcpy(saved,vpLease,sizeof saved);
    if (vtPort((uintptr_t)vpS,159,91,127,(uintptr_t)vpReg,4096) ||
        vtPort((uintptr_t)vpS+1,160,91,127,(uintptr_t)vpReg,4096) ||
        memcmp(vpLease,saved,sizeof saved) || memcmp(vpExpect,vpSpace,sizeof vpSpace)) return __LINE__;
    if (vpThrough(1)) return __LINE__;
    memcpy(saved,vpLease,sizeof saved);
    saved[1+VP_PHASE] = 8;
    if (vtPort((uintptr_t)vpS,160,91,127,(uintptr_t)vpSpace[0],4096) ||
        memcmp(vpLease,saved,sizeof saved) || memcmp(vpExpect,vpSpace,sizeof vpSpace)) return __LINE__;
    static const unsigned corrupt[] = {VT_UNIT, VT_EPOCH, VT_TABLES, VP_ROOT, VP_BIND, VP_MAP, VP_BASE, VP_FUEL};
    for (unsigned i = 0; i < sizeof corrupt/sizeof corrupt[0]; ++i) {
        if (vpThrough(5)) return __LINE__;
        vpS[corrupt[i]] ^= 1;
        if (vpPoll(0,8)) return __LINE__;
    }
    for (unsigned phase = 1; phase <= 6; ++phase) {
        if (vpThrough(phase)) return __LINE__;
        vpAck(phase);
        vpReg[0x34/4] = 2;
        if (vpPoll(0,8) || vpPoll(0,8)) return __LINE__;
    }
    /* Mutate one live dword after a valid sequence of earlier writes. */
    static const uint32_t broken[][3] = {
        {1,0,0x71}, {1,8,0}, {1,16,0x1001}, {1,0x1c,0x80000000}, {1,0x1c,0x04000000},
        {1,0x20,0x100000}, {1,0x2c,0x80000000}, {1,0xfc,0x80000000}, {1,0x38,0},
        {2,0x20,0}, {2,0x20,0x100400}, {2,0x1c,0x40000000}, {3,0x1c,0xc0000000},
        {3,0x38,0xc0000000}, {3,0xfc,0x90030000}, {4,0x1c,0}, {4,0x2c,0x20000000},
        {4,0x2c,0x30000000}, {4,0x2c,0x08000000}, {4,0x28,1}, {4,0xfc,0x90030000},
        {5,0xfc,0x10030000}, {5,0xfc,0x14030000}, {5,0xfc,0x12010000}, {5,0xfc,0x12020000},
        {5,0x2c,0xa0000000}, {5,0x1c,0x44000000}, {6,0x1c,0x80000000}, {6,0x1c,0xc2000000},
        {6,0x20,0x101000}, {6,0x24,1}, {6,0xfc,0}, {6,0x2c,0}, {6,0x34,1}, {6,0x34,0x40},
        {6,16,0xf00}, {6,8,0}, {6,0,UINT32_MAX}
    };
    for (unsigned i = 0; i < sizeof broken/sizeof broken[0]; ++i) {
        if (vpThrough(broken[i][0])) return __LINE__;
        vpAck(broken[i][0]);
        vpReg[broken[i][1]/4] = broken[i][2];
        if (vpPoll(0,8) || vpPoll(0,8)) return __LINE__;
    }

    /* Exhaust each wait independently. A late acknowledgement can never
       resume a timed-out command, even after TE was already issued. */
    for (unsigned phase = 3; phase <= 6; ++phase) {
        if (vpThrough(phase)) return __LINE__;
        for (unsigned left = 64; left > 1; --left)
            if (vpPoll(1,phase)) return __LINE__;
        if (vpPoll(0,8)) return __LINE__;
        vpAck(phase);
        if (vpPoll(0,8)) return __LINE__;
    }
    /* Share the credit across waits, succeed with exactly one remaining.
       Check the installed root against the independent grant decoder. */
    if (vpThrough(3)) return __LINE__;
    for (unsigned phase = 3; phase <= 6; ++phase) {
        for (unsigned i = 0; i < (phase == 6 ? 15u : 16u); ++i)
            if (vpPoll(1,phase)) return __LINE__;
        vpAck(phase);
        if (vpPoll(phase == 6 ? 2 : 1,phase+1)) return __LINE__;
    }
    uint64_t root = vpReg[0x20/4];
    if (vpS[VP_FUEL] != 1 || vpPoll(0,7) || vpOpen(160,0) ||
        vtWalk(root,0x21b,0x1000,1) != 0x105000 || vtWalk(root,0x21b,0x1000,2) ||
        vtWalk(root,0x21b,0x2000,2) != 0x106000 || vtWalk(root,0x21a,0x1000,1)) return __LINE__;
    return 0;
}
