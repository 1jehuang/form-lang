extern uint64_t hrInit(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_hrInit");
extern uint64_t hrStep(uint64_t,uint64_t) __asm__("fk_2_hrStep");

static int testHdaReset(void) {
    static const uint64_t trace[][4] = {
        /* action, offset, value, response */
        {6,32,0,0}, {4,76,0,0}, {1,76,0,0}, {4,92,0,0}, {1,92,0,0},
        {5,14,32767,0}, {6,8,0,0}, {3,8,0,0}, {7,0,200,0},
        {6,8,1,0}, {3,8,0,1}, {7,0,1000,0}, {6,32,0,0}, {5,12,0,0},
        {2,14,0,5}, {5,14,5,0}, {1,78,0,66}, {1,94,0,66},
        {4,78,2,0}, {1,78,0,66}, {4,94,2,0}, {1,94,0,66},
        {6,68,0,0}, {6,64,4096,0}, {6,84,0,0}, {6,80,8192,0},
        {5,74,32768,0}, {2,74,0,32768}, {5,74,0,0}, {2,74,0,0},
        {5,72,0,0}, {5,88,32768,0}, {2,88,0,0}, {5,90,1,0},
        {4,77,1,0}, {4,93,5,0}, {4,92,3,0}, {1,92,0,3},
        {4,76,2,0}, {1,76,0,2}
    };
    uint64_t s[20], p=(uint64_t)(uintptr_t)s;
    if (hrInit(p,4096,4096,80) || hrStep(p,1)) return __LINE__;
    if (hrInit(p,4097,8192,80) || hrInit(p,4096,1ULL<<32,80)) return __LINE__;
    if (hrInit(p,4096,8192,0)) return __LINE__;
    for (int mode=0;mode<7;mode++) {
        memset(s,0xaa,sizeof s);
        /* Init consumes one action. A retry needs one additional
         * observation before READY. Withhold it in mode 6. */
        uint64_t k=hrInit(p,4096,8192,mode==5 ? 42 : 41);
        for (size_t i=0;i<sizeof trace/sizeof trace[0];i++) {
            const uint64_t *t=trace[i];
            if (k!=t[0] || s[0]!=t[1] || s[1]!=t[2]) return __LINE__;
            if ((mode==1 && i==16) || (mode==2 && i==17) || (mode==3 && i==14)) {
                k=hrStep(p,0);
                break;
            }
            if (mode==4 && i==7) {
                for (int j=7;j<41;j++) {
                    if (k!=3 || s[0]!=8) return __LINE__;
                    k=hrStep(p,1);
                }
                break;
            }
            if (mode>=5 && i==27) {
                if (hrStep(p,0)!=2 || s[0]!=74) return __LINE__;
            }
            k=hrStep(p,t[3]);
        }
        if (mode==0 || mode==5) {
            if (k!=8 || s[2]!=5 || hrStep(p,0)!=8) return __LINE__;
            if (s[4] != 0) return __LINE__;
        } else if (k || hrStep(p,1)) return __LINE__;
    }
    return 0;
}
