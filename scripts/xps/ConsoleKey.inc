extern uint64_t nxKey(uint64_t, uint64_t) __asm__("fk_2_nxKey");
static int testConsoleKey(void) {
    uint8_t s[32] = {0};
    uint64_t ptr = (uint64_t)(uintptr_t)s;
    static const unsigned char normal[256] = {
        [1]=27,'1','2','3','4','5','6','7','8','9','0','-', [14]=8,
        [16]='Q','W','E','R','T','Y','U','I','O','P', [28]=13,
        [30]='A','S','D','F','G','H','J','K','L',':',
        [44]='Z','X','C','V','B','N','M', [52]='.','/', [57]=' '
    };
    static const uint64_t ext[256] = {[0x48]=256,[0x50]=257,[0x4b]=258,[0x4d]=259};
    for (unsigned d=0; d<256; ++d) {
        if (nxKey(ptr,256+d)!=normal[d] || s[0]!=(d==224?1:d==225?2:0)) return __LINE__;
        if (nxKey(ptr,0x4100) || s[0]) return __LINE__;
        if (nxKey(ptr,0x1e0) || nxKey(ptr,256+d)!=ext[d] || s[0]) return __LINE__;
        if (nxKey(ptr,(d<<8)|30)!=((d&225)==1?'A':0)) return __LINE__;
    }
    static const uint64_t steps[][3] = {
        {0x1e1,0,2},{0x11d,0,3},{0x145,0,4},{0x1e1,0,5},{0x19d,0,6},{0x1c5,0,0},
        {0x1e1,0,2},{0x11e,0,0},{0x12a,0,0},{0x11e,'A',0},{0x1aa,0,0},
        {0x1e0,0,1},{0x48,0,1},{0x2148,0,1},{0x148,256,0},
        {0x1e0,0,1},{0x8148,0,0},{0x148,0,0},{0x1e0,0,1},{0x10148,0,0}
    };
    for (size_t i=0; i<sizeof steps/sizeof steps[0]; ++i)
        if (nxKey(ptr,steps[i][0])!=steps[i][1] || s[0]!=steps[i][2]) return __LINE__;
    for (unsigned i=0; i<32; ++i) if (s[i]) return __LINE__;
    return 0;
}
