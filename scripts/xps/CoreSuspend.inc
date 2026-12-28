/* Serialized synthetic snapshots only. Physical numbers are never pointers. */
static int testCoreSuspend(void) {
    extern uint64_t pcArm(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_pcArm");
    extern uint64_t pcWake(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_pcWake");
    extern uint64_t pcCancel(uint64_t,uint64_t) __asm__("fk_2_pcCancel");
    extern uint64_t pmBegin(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_pmBegin");
    extern uint64_t pmAck(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_pmAck");
    extern uint64_t pmFinish(uint64_t,uint64_t) __asm__("fk_2_pmFinish");
    struct {
        uint64_t state[10], cfg[5], map[3], fresh[3];
        uint8_t shadow[64], fadt[276];
    } x = {
        .map = {2,0x100000065ULL,0x200000066ULL},
        .shadow = {'F','A','C','S',64,[8]=123,[20]=2,[32]=3},
        .fadt = {'F','A','C','P',20,1,0,0,6,[131]=6,[132]=64,[133]=32,[136]=1}
    };
    uint8_t before[sizeof x], idle[64], armed[64];
    uint64_t s = (uintptr_t)x.state, c = (uintptr_t)x.cfg;
    uint64_t m = (uintptr_t)x.map, w = (uintptr_t)x.fresh;
    unsigned sum = 0;
    for (unsigned i = 0; i < 276; ++i) sum += x.fadt[i];
    x.fadt[9] = (uint8_t)(0u - sum);
    memcpy(idle,x.shadow,64);
    memcpy(x.fresh,x.map,sizeof x.map);
    x.cfg[0] = (uintptr_t)x.fadt;
    x.cfg[1] = (uintptr_t)x.shadow;
    x.cfg[2] = 0x100002040ULL;
    x.cfg[3] = 0x7ffffffff000ULL;
    x.cfg[4] = 4096;
#define PCS_REFUSE(call) do { \
    memcpy(before,&x,sizeof x); \
    if ((call) != 0 || memcmp(before,&x,sizeof x)) return __LINE__; \
} while (0)
    PCS_REFUSE(pcArm(s,1,c,0,0));
    PCS_REFUSE(pcCancel(s,0));
    /* Separate histories: ordinary resume, failed entry, incomplete park. */
    for (uint64_t e = 1; e <= 3; ++e) {
        if (pmBegin(s,2,m,0,0) != e) return __LINE__;
        PCS_REFUSE(pcWake(s,e,2,w));
        PCS_REFUSE(pcCancel(s,e-1));
        PCS_REFUSE(pcArm(s,e,c,0,0));
        if (e == 3) {
            if (pcCancel(s,e) != 1) return __LINE__;
        } else {
            if (pmAck(s,e,1,1,x.map[1]) != 1) return __LINE__;
            PCS_REFUSE(pcArm(s,e-1,c,0,0));
            PCS_REFUSE(pcArm(s,e,c,1,0));
            PCS_REFUSE(pcArm(s,e,c,0,1));
            x.fadt[275] = 1;
            PCS_REFUSE(pcArm(s,e,c,0,0));
            x.fadt[275] = 0;
            x.shadow[16] = 1;
            PCS_REFUSE(pcArm(s,e,c,0,0));
            x.shadow[16] = 0;
            x.cfg[2] = 0x2040;
            PCS_REFUSE(pcArm(s,e,c,0,0));
            x.cfg[2] = 0x100002040ULL;
            const uint64_t invalid[] = {0,4097,0x100002000ULL,1ULL<<47};
            for (unsigned i = 0; i < sizeof invalid / sizeof invalid[0]; ++i) {
                x.cfg[3] = invalid[i];
                PCS_REFUSE(pcArm(s,e,c,0,0));
            }
            x.cfg[3] = e == 1 ? 0x7ffffffff000ULL : 4096;
            x.cfg[4] = 0;
            PCS_REFUSE(pcArm(s,e,c,0,0));
            x.cfg[4] = 4097;
            PCS_REFUSE(pcArm(s,e,c,0,0));
            x.cfg[4] = e == 1 ? 4096 : 1;
            memcpy(armed,idle,64);
            for (unsigned i = 0; i < 8; ++i) armed[24+i] = (uint8_t)(x.cfg[3] >> (8*i));
            armed[36] = 1;
            if (pcArm(s,e,c,0,0) != 1 || x.state[0] != 2 || memcmp(armed,x.shadow,64)) return __LINE__;
            PCS_REFUSE(pcArm(s,e,c,0,0));
            PCS_REFUSE(pcWake(s,e-1,2,w));
            PCS_REFUSE(pcCancel(s,e-1));
            const uint8_t corrupt[][2] = {{0,1},{20,2},{28,1},{36,1},{39,1}};
            for (unsigned i = 0; i < sizeof corrupt / sizeof corrupt[0]; ++i) {
                x.shadow[corrupt[i][0]] ^= corrupt[i][1];
                PCS_REFUSE(pcWake(s,e,2,w));
                PCS_REFUSE(pcCancel(s,e));
                x.shadow[corrupt[i][0]] ^= corrupt[i][1];
            }
            if (e == 1) {
                PCS_REFUSE(pcWake(s,e,1,w));
                PCS_REFUSE(pcWake(s,e,2,0));
                x.fresh[0] = 1;
                PCS_REFUSE(pcWake(s,e,2,w));
                x.fresh[0] = 2;
                x.fresh[2] ^= 1ULL << 32;
                PCS_REFUSE(pcWake(s,e,2,w));
                x.fresh[2] = x.map[2];
                if (pcWake(s,e,2,w) != 1) return __LINE__;
            } else if (pcCancel(s,e) != 1) return __LINE__;
        }
        if (x.state[0] != 3 || x.state[4] != 1 || x.state[5] || memcmp(idle,x.shadow,64)) return __LINE__;
        PCS_REFUSE(pcWake(s,e,2,w));
        PCS_REFUSE(pcCancel(s,e));
        PCS_REFUSE(pmFinish(s,e));
        if (pmAck(s,e,3,1,x.map[1]) != 1 || pmFinish(s,e) != 1 || x.state[0]) return __LINE__;
    }
#undef PCS_REFUSE
    return 0;
}
