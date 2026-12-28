extern uint64_t ihMove(uint64_t, uint64_t, uint64_t) __asm__("fk_3_ihMove");

static uint64_t padMotionTip(uint64_t id, uint64_t x, uint64_t y) {
    return 3 | (id << 16) | (x << 32) | (y << 48);
}
static int padMotionRejected(uint64_t *s, uint64_t layout, uint64_t sample) {
    uint64_t before[8];
    memcpy(before, s, sizeof before);
    return ihMove((uint64_t)(uintptr_t)s, layout, sample) == 0 &&
           !memcmp(before, s, sizeof before);
}
static int testPadMotion(void) {
    uint64_t s[8] = {320,200};
    const uint64_t p = (uint64_t)(uintptr_t)s;
    const uint64_t layout = (800ULL << 32) | (1280ULL << 16) | 0x507;
    const uint64_t tip = padMotionTip(63,100,200);
    const uint64_t edge = padMotionTip(63,1280,800);
    if (ihMove(0,layout,1) || ihMove(p+1,layout,1) || ihMove(~63ULL,layout,1)) return __LINE__;
    if (ihMove(p,layout,tip|256)!=2 || s[0]!=320 || s[1]!=200 || s[2]!=1 ||
        s[3]!=1 || s[4]!=63 || s[5]!=100 || s[6]!=200 || s[7]!=layout) return __LINE__;
    const uint64_t badSamples[] = {0,257,tip|4,tip|512,tip|(1ULL<<22),tip|(1ULL<<31),
        2|(1ULL<<32),padMotionTip(0,1281,0),padMotionTip(0,0,801)};
    for (size_t i=0;i<sizeof badSamples/sizeof *badSamples;i++)
        if (!padMotionRejected(s,layout,badSamples[i])) return __LINE__;
    const uint64_t badLayouts[] = {0,layout-7,layout-0x500,layout+256,
        layout|(1ULL<<48),layout&0xffffffffULL,layout&~(65535ULL<<16)};
    for (size_t i=0;i<sizeof badLayouts/sizeof *badLayouts;i++)
        if (!padMotionRejected(s,badLayouts[i],1)) return __LINE__;
    const uint64_t invalid[] = {640,400,2,2,64,1281,801,0};
    for (size_t i=0;i<8;i++) {
        uint64_t saved=s[i];
        s[i]=invalid[i];
        if (!padMotionRejected(s,layout,1)) return __LINE__;
        s[i]=saved;
    }
    if (ihMove(p,layout,padMotionTip(63,121,159))!=2 || s[0]!=330 || s[1]!=180 || s[2]) return __LINE__;
    if (ihMove(p,layout,edge)!=2 || s[0]!=639 || s[1]!=399) return __LINE__;
    if (ihMove(p,layout,padMotionTip(63,0,0))!=2 || s[0] || s[1]) return __LINE__;
    if (ihMove(p,layout,padMotionTip(0,900,600))!=2 || s[0] || s[1] || s[4]) return __LINE__;
    if (ihMove(p,layout+1,padMotionTip(0,1100,800))!=2 || s[0] || s[1] || s[7]!=layout+1) return __LINE__;
    if (ihMove(p,layout,258)!=1 || !s[2] || s[3] || s[7]) return __LINE__;
    if (ihMove(p,layout,edge)!=2 || s[0] || s[1] || s[2]) return __LINE__;
    if (ihMove(p,layout,2)!=1 || s[2] || s[3]) return __LINE__;
    if (ihMove(p,layout,tip|256)!=2 || ihMove(p,layout,edge|256)!=2) return __LINE__;
    if (ihMove(p,layout,1)!=1 || s[0]!=590 || s[1]!=300) return __LINE__;
    for (size_t i=2;i<8;i++) if (s[i]) return __LINE__;
    s[4]=1;
    if (!padMotionRejected(s,layout,tip)) return __LINE__;
    return 0;
}
