static int testPanelInk(void) {
    extern uint64_t nxBox(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_6_nxBox");
    extern uint64_t nxDigits(uint64_t,uint64_t) __asm__("fk_2_nxDigits");
    static uint32_t pixels[256002];
    static const struct { uint64_t v; const char *s; } digits[] = {
        {0,"0"}, {9,"9"}, {10,"10"}, {99,"99"}, {100,"100"}, {10001,"10001"},
        {UINT64_C(10000000000000000000),"10000000000000000000"},
        {UINT64_MAX,"18446744073709551615"}
    };
    unsigned char buf[26];
    if (nxDigits(0,UINT64_MAX)) return __LINE__;
    for (size_t i=0; i<sizeof digits/sizeof digits[0]; ++i) {
        memset(buf,0xa5,sizeof buf);
        size_t n=0;
        while (digits[i].s[n]) ++n;
        if (nxDigits((uint64_t)(uintptr_t)(buf+1),digits[i].v)!=n) return __LINE__;
        if (memcmp(buf+1,digits[i].s,n) || buf[0]!=0xa5) return __LINE__;
        for (size_t j=n+1; j<sizeof buf; ++j) if (buf[j]!=0xa5) return __LINE__;
    }
    uint64_t dst=(uint64_t)(uintptr_t)(pixels+1);
    memset(pixels,0xa5,sizeof pixels);
    if (nxBox(0,0,0,1,1,1)) return __LINE__;
    if (nxBox(dst,0,0,0,1,1) || nxBox(dst,0,0,1,0,1)) return __LINE__;
    if (nxBox(dst,639,399,2,1,1) || nxBox(dst,639,399,1,2,1)) return __LINE__;
    if (nxBox(dst,0,0,641,1,1) || nxBox(dst,0,0,1,401,1)) return __LINE__;
    if (nxBox(dst,UINT64_MAX,0,2,1,1) || nxBox(dst,0,UINT64_MAX,1,2,1)) return __LINE__;
    if (nxBox(dst,0,0,1,1,0x1000000) || nxBox(dst,0,0,1,1,UINT64_MAX)) return __LINE__;
    for (size_t i=0;i<256002;++i) if (pixels[i]!=0xa5a5a5a5u) return __LINE__;
    if (nxBox(dst,0,0,640,400,0xffffff)!=1) return __LINE__;
    for (size_t i=1;i<=256000;++i) if (pixels[i]!=0xffffff) return __LINE__;
    if (nxBox(dst,17,33,9,3,0x123456)!=1) return __LINE__;
    if (nxBox(dst,639,399,1,1,0)!=1) return __LINE__;
    for (size_t i=0;i<256000;++i) {
        size_t x=i%640,y=i/640;
        uint32_t color=(x>=17 && x<26 && y>=33 && y<36) ? 0x123456 : 0xffffff;
        if (pixels[i+1]!=(i==255999 ? 0 : color)) return __LINE__;
    }
    if (pixels[0]!=0xa5a5a5a5u || pixels[256001]!=0xa5a5a5a5u) return __LINE__;
    return 0;
}
