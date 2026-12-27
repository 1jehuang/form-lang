extern uint64_t wdRx(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_wdRx");
extern uint64_t wdTx(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_6_wdTx");
static int testWlanData(void) {
    static uint8_t eth[1515] = {2,1,2,3,4,5, 6,7,8,9,10,11, 0x86,0xdd};
    static const uint8_t ap[6] = {10,12,13,14,15,16};
    static const uint8_t snap[6] = {0xaa,0xaa,3,0,0,0};
    static uint8_t frame[1535], result[1515];
    uint64_t e=(uintptr_t)eth, f=(uintptr_t)frame, r=(uintptr_t)result, a=(uintptr_t)ap;
    for (size_t i=14;i<1515;i++) eth[i]=(uint8_t)(i*37);
    for (unsigned tid=0;tid<=8;tid++) {
        unsigned h=tid==8?24:26, n=tid==0?15:1514, m=n+h-6;
        memset(frame,0x55,sizeof frame);
        if (wdTx(e,n,f,m-1,a,tid) || wdTx(e,n,f,m,a,9) || wdTx(e,14,f,m,a,tid) || wdTx(e,1515,f,1535,a,tid)) return __LINE__;
        for (size_t i=0;i<sizeof frame;i++) if (frame[i]!=0x55) return __LINE__;
        if (wdTx(e,n,f,m,a,tid)!=m || frame[m]!=0x55) return __LINE__;
        if (frame[0]!=(tid==8?8:136) || frame[1]!=1 || frame[2] || frame[3] || frame[22] || frame[23]) return __LINE__;
        if (tid!=8 && (frame[24]!=tid || frame[25])) return __LINE__;
        if (memcmp(frame+4,ap,6) || memcmp(frame+10,eth+6,6) || memcmp(frame+16,eth,6)) return __LINE__;
        if (memcmp(frame+h,snap,6) || memcmp(frame+h+6,eth+12,n-12)) return __LINE__;
        memset(result,0x66,sizeof result);
        if (wdRx(f,m,r,n)) return __LINE__;
        frame[1]=2;
        memcpy(frame+4,eth,6); memcpy(frame+10,ap,6); memcpy(frame+16,eth+6,6);
        if (wdRx(f,m,r,n-1) || wdRx(f,h+8,r,n) || wdRx(f,h+1509,r,1515)) return __LINE__;
        const unsigned off[]={0,0,1,1,1,1,22,h,h+5,h+6,24};
        const unsigned mask[]={1,64,1,4,64,128,1,1,1,0x86,128};
        for (unsigned j=0;j<(tid==8?10u:11u);j++) {
            frame[off[j]]^=mask[j];
            if (wdRx(f,m,r,n)) return __LINE__;
            frame[off[j]]^=mask[j];
        }
        for (size_t i=0;i<sizeof result;i++) if (result[i]!=0x66) return __LINE__;
        if (wdRx(f,m,r,n)!=n || memcmp(result,eth,n) || result[n]!=0x66) return __LINE__;
    }
    return 0;
}
