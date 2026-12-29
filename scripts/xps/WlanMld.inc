/* An already admitted synthetic MPDU in a completed SC queue-zero loan.
 * Guest RAM only. All addresses and payloads below are invented. */
static int testWlanMld(void) {
    extern uint64_t wrInit(uint64_t,uint64_t) __asm__("fk_2_wrInit");
    extern uint64_t wrTake(uint64_t) __asm__("fk_1_wrTake");
    extern uint64_t wrRecycle(uint64_t,uint64_t) __asm__("fk_2_wrRecycle");
    extern uint64_t wmRx(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_wmRx");
    static _Alignas(4096) uint8_t queue[0x2a000], pool[64][4096];
    const uint8_t addresses[18] = {2,1,2,3,4,5, 6,6,7,8,9,10, 10,11,12,13,14,15};
    const uint8_t snap[8] = {0xaa,0xaa,3,0,0,0,0x88,0xb5};
    const uint8_t want[17] = {2,1,2,3,4,5, 10,11,12,13,14,15, 0x88,0xb5, 9,8,7};
    uint8_t out[1516], expect[1516], original[112];
    uint64_t q=(uintptr_t)queue, dst=(uintptr_t)(out+1);
    if (wrInit(q,UINT64_C(0x90000000))!=0x02000040) return __LINE__;
    uint8_t *pkt=pool[17], *desc=pkt+8, *frame=desc+64;
    /* 35 bytes, 4-byte FCS, 1 external alignment byte. */
    pkt[0]=108; pkt[3]=0xe6;
    pkt[4]=0xc1; pkt[6]=0x21; pkt[7]=0x80;
    desc[0]=39; desc[2]=0x20; desc[3]=12;
    desc[12]=7; desc[15]=0x1c; desc[19]=0x7f;
    frame[0]=8; frame[1]=2; frame[22]=0x30;
    memcpy(frame+4,addresses,18);
    memcpy(frame+24,snap,8);
    frame[32]=9; frame[33]=8; frame[34]=7;
    memset(frame+35,0xed,5);
    queue[0x20000]=18; queue[0x28000]=1;
    uint64_t id=wrTake(q);
    if (id!=18) return __LINE__;
    uint64_t p=(uintptr_t)pool[id-1];
    memcpy(original,pkt,sizeof original);
    memset(out,0x5a,sizeof out);
    memset(expect,0x5a,sizeof expect);
    memcpy(expect+1,want,sizeof want);
    if (wmRx(p,4096,dst,17)!=17 || memcmp(out,expect,sizeof out) ||
        memcmp(pkt,original,sizeof original)) return __LINE__;

    /* Short/foreign notifications, layout/trailer disagreements, aggregation,
     * bad status, active BA, mismatched FC, fragments and damaged SNAP. */
    memset(out,0x5a,sizeof out);
    memset(expect,0x5a,sizeof expect);
    if (wmRx(0,4096,dst,17) || wmRx(p,4096,0,17) || wmRx(p,4096,dst,16)) return __LINE__;
    for (unsigned cap=0; cap<112; ++cap) if (wmRx(p,cap,dst,17)) return __LINE__;
    const uint8_t corrupt[][2] = {
        {0,2},{0,8},{0,1},{1,0x40},{2,1},{4,1},{5,1},{7,0x80},
        {8,8},{9,1},{10,0x10},{11,1},{11,0x20},{11,0x40},{12,1},{13,0x20},
        {20,1},{20,2},{20,8},{20,0x20},{20,0x40},{20,0x80},{21,1},{21,8},
        {21,0x80},{22,0x40},{27,1},{27,0x80},{72,0x80},{73,1},{73,4},
        {73,8},{73,0x40},{94,1},{96,1}
    };
    for (size_t i=0; i<sizeof corrupt/sizeof *corrupt; ++i) {
        pkt[corrupt[i][0]] ^= corrupt[i][1];
        if (wmRx(p,4096,dst,1514)) return __LINE__;
        pkt[corrupt[i][0]] ^= corrupt[i][1];
    }
    if (memcmp(out,expect,sizeof out) || memcmp(pkt,original,sizeof original)) return __LINE__;

    /* Exact length without frame trailer or dword alignment. Both ordinary
     * and QoS, one byte through the full MTU. No fallback on oversize. */
    desc[2]=0;
    for (unsigned qos=0; qos<2; ++qos) {
        unsigned h=qos ? 26 : 24;
        desc[3]=h/2;
        frame[0]=qos ? 0x88 : 8;
        frame[1]=0x32;
        frame[24]=7; frame[25]=0;
        memcpy(frame+h,snap,8);
        const unsigned sizes[] = {1,1500,1501};
        for (size_t i=0; i<sizeof sizes/sizeof *sizes; ++i) {
            unsigned payload=sizes[i];
            uint16_t len=h+8+payload, wire=4+64+len;
            memcpy(pkt,&wire,2);
            memcpy(desc,&len,2);
            memset(out,0xc6,sizeof out);
            memset(expect,0xc6,sizeof expect);
            for (unsigned j=0; j<payload; ++j) frame[h+8+j]=j*17+1;
            if (payload<=1500) {
                memcpy(expect+1,want,14);
                memcpy(expect+15,frame+h+8,payload);
            }
            if (wmRx(p,4+wire,dst,1514)!=(payload<=1500 ? 14+payload : 0) ||
                memcmp(out,expect,sizeof out)) return __LINE__;
        }
    }
    if (wrRecycle(q,id) || wrTake(q)) return __LINE__;
    return 0;
}
