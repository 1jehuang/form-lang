extern uint64_t niqSize(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_5_niqSize");
extern uint64_t niqQueues(uint64_t, uint64_t) __asm__("fk_2_niqQueues");

static int testNvmIdentify(void) {
    uint8_t ctrl[4096] = {0}, ns[4096] = {0};
    const uint64_t c = (uint64_t)(uintptr_t)ctrl, n = (uint64_t)(uintptr_t)ns;
    const uint64_t vs = 0x10400, cap = (UINT64_C(1) << 37) | 63;
    if (niqQueues(cap, vs) != 4) return __LINE__;
    if (niqQueues(cap | (UINT64_C(8) << 32), vs) != 1024) return __LINE__;
    if (niqQueues(cap | (UINT64_C(9) << 32), vs)) return __LINE__;
    if (niqQueues(cap | (UINT64_C(1) << 48), vs)) return __LINE__;
    if (niqQueues(cap - 1, vs) || niqQueues(63, vs)) return __LINE__;
    if (niqQueues(cap, 0x20000)) return __LINE__;
    ctrl[81] = 4; ctrl[82] = 1;
    ctrl[512] = 0x66; ctrl[513] = 0x44; ctrl[516] = 2;
    ns[4] = ns[12] = 1; /* NSZE = NCAP = 2^32 blocks */
    ns[130] = 9;
    if (niqSize(c,4096,n,4096,2) != 512) return __LINE__;
    if (niqSize(c,4095,n,4096,2) || niqSize(c,4096,n,4097,2)) return __LINE__;
    if (niqSize(c,4096,n,4096,0) || niqSize(c,4096,n,4096,3)) return __LINE__;
    if (niqSize(c,4096,n,4096,UINT64_C(0x100000001))) return __LINE__;
    ns[26] = 15; ns[190] = 12; ns[191] = 3;
    if (niqSize(c,4096,n,4096,1)) return __LINE__;
    ns[25] = 15; ctrl[77] = 19;
    if (niqSize(c,4096,n,4096,1) != 4096) return __LINE__;
    ctrl[77] = 20;
    if (niqSize(c,4096,n,4096,1)) return __LINE__;
    ctrl[77] = 1; ns[26] = 31;
    if (niqSize(c,4096,n,4096,1)) return __LINE__;
    ns[26] = 15; ns[188] = 8;
    if (niqSize(c,4096,n,4096,1)) return __LINE__;
    ns[188] = 0; ns[29] = 1;
    if (niqSize(c,4096,n,4096,1)) return __LINE__;
    ns[29] = 0; ns[190] = 10;
    if (niqSize(c,4096,n,4096,1)) return __LINE__;
    ns[190] = 12; ns[20] = 2;
    if (niqSize(c,4096,n,4096,1)) return __LINE__;
    ns[20] = 0; ns[4] = 0;
    if (niqSize(c,4096,n,4096,1)) return __LINE__;
    ns[4] = 1; ns[12] = 0;
    if (niqSize(c,4096,n,4096,1)) return __LINE__;
    ns[12] = 1;
    if (niqSize(c,4096,n,4096,1) != 4096) return __LINE__;
    return 0;
}
