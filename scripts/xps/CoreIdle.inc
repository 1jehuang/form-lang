/* Private guest RAM only. These tickets do not attest to any real device. */
static void ciChecksum(uint8_t *p) {
    unsigned sum = 0;
    p[9] = 0;
    for (unsigned i = 0; i < 276; ++i) sum += p[i];
    p[9] = (uint8_t)(0u - sum);
}

static int testCoreIdle(void) {
    extern uint64_t ciFadt(uint64_t,uint64_t) __asm__("fk_2_ciFadt");
    extern uint64_t ciBegin(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_6_ciBegin");
    extern uint64_t ciEnter(uint64_t,uint64_t,uint64_t) __asm__("fk_3_ciEnter");
    extern uint64_t ciAbort(uint64_t,uint64_t) __asm__("fk_2_ciAbort");
    extern uint64_t ciWake(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_ciWake");
    extern uint64_t ciFinish(uint64_t,uint64_t,uint64_t) __asm__("fk_3_ciFinish");
    extern uint64_t pmAck(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_pmAck");
    struct CiImage {
        uint64_t state[10], ticket[9], map[4], fresh[4];
        uint8_t fadt[276];
    } x = {
        .ticket = {1,0,0,63,0,0,0x8000000000000001ULL,0,7},
        .map = {2,0x100000065ULL,0x200000066ULL,0x300000067ULL},
        .fadt = {'F','A','C','P',20,1,0,0,6,[114]=0x20,[131]=6}
    }, before;
    uint64_t *st = x.state, *r = x.ticket;
    uint64_t s = (uintptr_t)st, t = (uintptr_t)r, f = (uintptr_t)x.fadt;
    uint64_t m = (uintptr_t)x.map, w = (uintptr_t)x.fresh, sources = r[6];
    memcpy(x.fresh,x.map,sizeof x.map);
    ciChecksum(x.fadt);
    /* A refusal may advance only the one-shot serial, and only if bound. */
#define CI_REFUSE(spent,call) do { \
    memcpy(&before,&x,sizeof x); \
    if (spent) before.state[6] = r[2]; \
    if ((call) || memcmp(&before,&x,sizeof x)) return __LINE__; \
} while (0)
#define CI_SPEND(call) do { ++r[2]; CI_REFUSE(1,call); CI_REFUSE(0,call); } while (0)
    if (ciFadt(f,276) != 1 || ciFadt(0,276) || ciFadt(UINT64_MAX-128,276) || ciFadt(f,275)) return __LINE__;
    x.fadt[275] ^= 1;
    r[2] = 1;
    CI_REFUSE(0,ciFadt(f,276));
    CI_REFUSE(0,ciBegin(s,3,m,f,276,t));
    x.fadt[275] ^= 1;
    const unsigned invalid[][2] = {
        {0,0},{4,21},{8,5},{111,1},{114,0},{114,0xe0},{115,1},{131,4},{131,7},{131,0x15}
    };
    for (unsigned i = 0; i < sizeof invalid / sizeof invalid[0]; ++i) {
        unsigned at = invalid[i][0];
        uint8_t saved = x.fadt[at];
        x.fadt[at] = (uint8_t)invalid[i][1];
        ciChecksum(x.fadt);
        CI_REFUSE(0,ciFadt(f,276));
        x.fadt[at] = saved;
    }
    x.fadt[131] = 5;
    x.fadt[114] = 0xb0; /* LPS0 with hardware-reduced ACPI and cache field 10b. */
    ciChecksum(x.fadt);
    if (ciFadt(f,276) != 1) return __LINE__;
    x.fadt[131] = 6;
    x.fadt[114] = 0x20;
    ciChecksum(x.fadt);
    CI_REFUSE(0,ciAbort(s,0));
    CI_REFUSE(0,ciBegin(s,3,m,f,276,0));
    st[1] = UINT64_MAX;
    r[0] = 0;
    CI_REFUSE(0,ciBegin(s,3,m,f,276,t)); /* Epoch cannot wrap to zero. */
    st[1] = 0;
    r[0] = 1;
    r[2] = 0;
    CI_REFUSE(0,ciBegin(s,3,m,f,276,t)); /* Zero serial. */
    r[2] = UINT64_MAX-2;
    CI_REFUSE(0,ciBegin(s,3,m,f,276,t)); /* No room for three transitions. */
    r[2] = 0;
    for (uint64_t bit = 1; bit <= 64; bit <<= 1) {
        r[3] = 63 ^ bit;
        CI_SPEND(ciBegin(s,3,m,f,276,t));
    }
    r[3] = 63;
    r[6] = 0;
    CI_SPEND(ciBegin(s,3,m,f,276,t));
    r[6] = sources;
    r[7] = 1;
    CI_SPEND(ciBegin(s,3,m,f,276,t));
    r[7] = 0;
    r[8] = UINT64_MAX;
    CI_SPEND(ciBegin(s,3,m,f,276,t));
    r[8] = 7;
    CI_SPEND(ciBegin(s,0,m,f,276,t));
    /* Wake, incomplete park abort, a cleared interrupt, a pending wake. */
    for (uint64_t e = 1; e <= 4; ++e) {
        r[0] = e-1;
        r[1] = 0;
        ++r[2];
        r[6] = sources;
        CI_REFUSE(0,ciBegin(s,3,m,f,276,t));
        r[0] = e;
        if (ciBegin(s,3,m,f,276,t) != e || st[0] != 1 || st[1] != e || st[6] != r[2] ||
            st[7] != sources || st[8] != r[8] || st[9]) return __LINE__;
        CI_REFUSE(0,ciBegin(s,3,m,f,276,t));
        CI_REFUSE(0,ciAbort(s,e-1));
        ++r[2];
        CI_REFUSE(0,ciEnter(s,e,t)); /* Fresh serial, wrong ticket phase. */
        r[1] = 1;
        r[2] -= 2;
        CI_REFUSE(0,ciEnter(s,e,t)); /* Older serial. */
        r[2] += 2;
        CI_REFUSE(0,ciEnter(s,e-1,t));
        CI_REFUSE(0,ciWake(s,e,t,3,w));
        CI_REFUSE(0,pmAck(s,e-1,1,1,x.map[1]));
        if (pmAck(s,e,1,1,x.map[1]) != 1) return __LINE__;
        CI_REFUSE(0,pmAck(s,e,1,1,x.map[1]));
        CI_SPEND(ciEnter(s,e,t)); /* One AP still missing. */
        if (e == 2) {
            if (ciAbort(s,e) != 1) return __LINE__;
        } else {
            if (pmAck(s,e,1,3,x.map[3]) != 1) return __LINE__;
            CI_REFUSE(0,ciEnter(s,e,t)); /* Earlier ticket cannot now commit. */
            r[4] = 1;
            CI_SPEND(ciEnter(s,e,t));
            r[4] = 0;
            r[5] = 1;
            CI_SPEND(ciEnter(s,e,t));
            r[5] = 0;
            r[6] = 1;
            CI_SPEND(ciEnter(s,e,t));
            r[6] = sources;
            --r[8];
            CI_SPEND(ciEnter(s,e,t));
            ++r[8];
            ++r[2];
            if (e == 3) ++r[8];
            if (e == 4) r[7] = 1;
            if (ciEnter(s,e,t) != (e == 1 ? 1u : 2u)) return __LINE__;
        }
        CI_REFUSE(0,ciEnter(s,e,t));
        CI_REFUSE(0,ciAbort(s,e));
        if (e == 1) {
            if (st[0] != 2) return __LINE__;
            r[1] = 2;
            CI_SPEND(ciWake(s,e,t,3,w)); /* Spurious, no cause. */
            r[7] = 1;
            CI_SPEND(ciWake(s,e,t,3,w)); /* No newer event. */
            ++r[8];
            r[6] = 1;
            CI_SPEND(ciWake(s,e,t,3,w)); /* Wake routing changed. */
            r[6] = sources;
            r[7] = 3;
            CI_SPEND(ciWake(s,e,t,3,w)); /* Mixed enabled and unknown. */
            r[7] = sources;
            r[3] = 61;
            CI_SPEND(ciWake(s,e,t,3,w));
            r[3] = 63;
            CI_SPEND(ciWake(s,e,t,3,m));
            CI_SPEND(ciWake(s,e,t,3,0));
            CI_SPEND(ciWake(s,e,t,2,w));
            x.fresh[3] ^= 1ULL << 32;
            CI_SPEND(ciWake(s,e,t,3,w));
            CI_REFUSE(0,ciAbort(s,e)); /* A bad resume cannot unlock abort. */
            x.fresh[3] = x.map[3];
            CI_REFUSE(0,ciWake(s,e,t,3,w));
            ++r[2];
            if (ciWake(s,e,t,3,w) != 1) return __LINE__;
        }
        if (st[0] != 3 || st[4] != 1 || st[5] || st[8] != r[8] || st[9] != r[7]) return __LINE__;
        CI_REFUSE(0,ciWake(s,e,t,3,w));
        CI_REFUSE(0,pmAck(s,e,1,3,x.map[3]));
        r[1] = 3;
        r[6] = r[7] = 0;
        if (pmAck(s,e,3,1,x.map[1]) != 1) return __LINE__;
        CI_SPEND(ciFinish(s,e,t)); /* Even an unconfirmed park must be fenced. */
        if (pmAck(s,e,3,3,x.map[3]) != 1) return __LINE__;
        CI_REFUSE(0,ciFinish(s,e,t));
        r[6] = 1;
        CI_SPEND(ciFinish(s,e,t));
        r[6] = 0;
        r[7] = 1;
        CI_SPEND(ciFinish(s,e,t));
        r[7] = 0;
        r[4] = 1;
        CI_SPEND(ciFinish(s,e,t));
        r[4] = 0;
        --r[8];
        CI_SPEND(ciFinish(s,e,t));
        ++r[8];
        ++r[2];
        if (ciFinish(s,e,t) != 1 || st[0] || st[7] || st[6] != r[2]) return __LINE__;
        CI_REFUSE(0,ciFinish(s,e,t));
    }
    /* Separate one-CPU ledger: last possible full success path, then no wrap. */
    memset(st,0,sizeof x.state);
    st[1] = UINT64_MAX-1;
    st[6] = UINT64_MAX-4;
    x.map[0] = x.fresh[0] = 1;
    r[0] = UINT64_MAX;
    r[1] = 0;
    r[2] = UINT64_MAX-3;
    r[6] = sources;
    r[8] = UINT64_MAX-1;
    if (ciBegin(s,1,m,f,276,t) != UINT64_MAX) return __LINE__;
    ++r[1]; ++r[2];
    if (ciEnter(s,r[0],t) != 1) return __LINE__;
    ++r[1]; ++r[2]; ++r[8];
    r[7] = 1;
    if (ciWake(s,r[0],t,1,w) != 1) return __LINE__;
    ++r[1]; ++r[2];
    r[6] = r[7] = 0;
    if (ciFinish(s,r[0],t) != 1 || st[0] || st[6] != UINT64_MAX) return __LINE__;
    r[0] = r[1] = 0;
    CI_REFUSE(0,ciBegin(s,1,m,f,276,t));
#undef CI_SPEND
#undef CI_REFUSE
    return 0;
}
