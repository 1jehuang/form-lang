static int testPciPolicy(void) {
    extern uint64_t ppCommand(uint64_t, uint64_t) __asm__("fk_2_ppCommand");
    uint8_t h[256] = { [0]=0x86, [1]=0x80, [9]=2, [10]=8, [11]=1, [16]=4, [20]=1 };
    uint64_t p = (uint64_t)(uintptr_t)h;
    if (ppCommand(p,1)!=0x406 || ppCommand(p,2) || ppCommand(p,0)) return __LINE__;
    h[20]=0;
    if (ppCommand(p,1)) return __LINE__;
    h[19]=0xf0;
    for (unsigned i=0;i<16;i++) {
        h[16]=(uint8_t)i;
        if (ppCommand(p,1)!=((i==0 || i==4)?0x406u:0u)) return __LINE__;
    }
    h[16]=0;
    h[14]=1;
    if (ppCommand(p,1)) return __LINE__;
    h[14]=128;
    for (unsigned i=0;i<16;i++) {
        unsigned bit=1u<<i;
        h[4]=(uint8_t)bit; h[5]=(uint8_t)(bit>>8);
        if (ppCommand(p,1)!=((bit&0xf880)?0u:(bit|0x406))) return __LINE__;
    }
    h[4]=0x42; h[5]=1;
    h[6]=16;
    if (ppCommand(p,1)) return __LINE__;
    h[52]=128; h[128]=16; h[129]=64; h[130]=2;
    h[64]=17; h[65]=96; h[96]=1; h[98]=3;
    if (ppCommand(p,1)!=0x546) return __LINE__;
    h[67]=128;
    if (ppCommand(p,1)) return __LINE__;
    h[67]=0; h[100]=3;
    if (ppCommand(p,1)) return __LINE__;
    h[100]=0; h[97]=128;
    if (ppCommand(p,1)) return __LINE__;
    h[97]=68; h[68]=5;
    if (ppCommand(p,1)) return __LINE__;
    h[97]=248; h[248]=1; h[250]=3;
    if (ppCommand(p,1)) return __LINE__;
    memset(h+64,0,192);
    h[9]=0; h[10]=3; h[11]=4;
    h[52]=96; h[96]=5; h[98]=128;
    if (ppCommand(p,2)!=0x546 || ppCommand(p,1)) return __LINE__;
    h[98]=129;
    if (ppCommand(p,2)) return __LINE__;
    h[98]=128; h[97]=97;
    if (ppCommand(p,2)) return __LINE__;
    h[97]=32;
    if (ppCommand(p,2)) return __LINE__;
    h[97]=252; h[252]=1;
    if (ppCommand(p,2)) return __LINE__;
    h[97]=248; h[248]=1; h[250]=3; h[252]=0;
    if (ppCommand(p,2)!=0x546) return __LINE__;
    h[6]=0;
    if (ppCommand(p,2)) return __LINE__;
    return 0;
}
