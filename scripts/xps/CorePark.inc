static int testCorePark(void) {
    extern uint64_t pmBegin(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_5_pmBegin");
    extern uint64_t pmAck(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_5_pmAck");
    extern uint64_t pmSleep(uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_4_pmSleep");
    extern uint64_t pmAbort(uint64_t, uint64_t) __asm__("fk_2_pmAbort");
    extern uint64_t pmResume(uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_4_pmResume");
    extern uint64_t pmFinish(uint64_t, uint64_t) __asm__("fk_2_pmFinish");
    uint64_t state[6] = {0}, map[65] = {2}, wake[65];
    uint64_t s = (uintptr_t)state, m = (uintptr_t)map, w = (uintptr_t)wake;
    for (uint64_t i = 1; i <= 64; ++i) map[i] = (i << 32) | (100 + i);
    memcpy(wake, map, sizeof map);
    if (pmBegin(s,0,m,0,0) || pmBegin(s,65,m,0,0)) return __LINE__;
    if (pmBegin(s,64,m,1,0) || pmBegin(s,64,m,0,1)) return __LINE__;
    if (pmBegin(s,64,m,0,0) != 1 || state[0] != 1) return __LINE__;
    if (pmAck(s,1,1,2,map[2]) || pmAck(s,1,1,1,map[3])) return __LINE__;
    if (pmAck(s,1,1,0,2) || pmAck(s,1,1,65,0)) return __LINE__;
    if (pmAck(s,1,3,64,map[64]) || pmSleep(s,1,0,0)) return __LINE__;
    for (uint64_t i = 1; i <= 64; ++i)
        if (i != 2 && pmAck(s,1,1,i,map[i]) != 1) return __LINE__;
    if (state[5] != UINT64_MAX - 2 || pmAck(s,1,1,64,map[64])) return __LINE__;
    if (pmSleep(s,1,1,0) || pmSleep(s,1,0,1)) return __LINE__;
    if (pmSleep(s,1,0,0) != 1 || state[0] != 2) return __LINE__;
    wake[64] ^= UINT64_C(1) << 32;
    if (pmResume(s,1,64,w) || state[0] != 2) return __LINE__;
    wake[64] = map[64]; wake[0] = 1;
    if (pmResume(s,1,64,w)) return __LINE__;
    wake[0] = 2;
    if (pmResume(s,1,63,w) || pmResume(s,1,64,w) != 1) return __LINE__;
    if (pmFinish(s,1) || state[0] != 3) return __LINE__;
    for (uint64_t i = 1; i <= 64; ++i)
        if (i != 2 && pmAck(s,1,3,i,map[i]) != 1) return __LINE__;
    if (pmFinish(s,1) != 1 || state[0]) return __LINE__;
    if (pmBegin(s,3,m,0,0) != 2 || pmAck(s,1,1,1,map[1])) return __LINE__;
    if (!pmAck(s,2,1,1,map[1]) || pmAbort(s,1) || !pmAbort(s,2)) return __LINE__;
    if (pmAck(s,2,1,3,map[3]) || pmAck(s,1,3,1,map[1])) return __LINE__;
    if (!pmAck(s,2,3,1,map[1]) || pmFinish(s,2)) return __LINE__;
    if (!pmAck(s,2,3,3,map[3]) || !pmFinish(s,2)) return __LINE__;
    map[0] = wake[0] = 1;
    state[1] = UINT64_MAX - 1;
    if (pmBegin(s,1,m,0,0) != UINT64_MAX || !pmSleep(s,UINT64_MAX,0,0)) return __LINE__;
    if (!pmResume(s,UINT64_MAX,1,w) || !pmFinish(s,UINT64_MAX)) return __LINE__;
    if (pmBegin(s,1,m,0,0) || state[1] != UINT64_MAX || state[0]) return __LINE__;
    return 0;
}
