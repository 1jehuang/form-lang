static int testNvmDoor(void) {
    extern uint64_t ndInit(uint64_t,uint64_t,uint64_t) __asm__("fk_3_ndInit");
    extern uint64_t ndStart(uint64_t,uint64_t) __asm__("fk_2_ndStart");
    extern uint64_t ndPoll(uint64_t,uint64_t) __asm__("fk_2_ndPoll");
    uint64_t state[10], before[10];
    uint16_t entry[8] = {0};
    const uint64_t s = (uint64_t)(uintptr_t)state;
    const uint64_t e = (uint64_t)(uintptr_t)entry;
    memset(state, 0xa5, sizeof state);
    memcpy(before, state, sizeof state);
    if (ndInit(s,2,4) || ndInit(s,1,2) || ndInit(s,0,12) || ndInit(s,0,2048)
        || memcmp(before,state,sizeof state)) return __LINE__;
    for (uint64_t q=0; q<=1; ++q) {
        for (uint64_t d=4; d<=1024; d*=2) {
            const uint64_t sq = q ? 4096+2*d : 4096;
            const uint64_t cq = q ? 4096+3*d : 4096+d;
            uint64_t want[10] = {0,q,d,0,0,1,0,0,0,0};
            if (ndInit(s,q,d)!=1 || ndStart(s,65536) || ndPoll(s,e)
                || memcmp(want,state,sizeof state)) return __LINE__;
            for (unsigned i=0; i<128; ++i) {
                unsigned next = (i+1)%64, phase = i<64;
                unsigned cid = i==0 ? 0 : 65536-i;
                unsigned sc = i%5==1 ? 0xa7 : 0;
                unsigned sct = i%7==2 ? 3 : 0;
                if (ndStart(s,cid)!=((sq<<32)|next)) return __LINE__;
                want[0]=1; want[3]=next; want[6]=cid;
                memset(entry,0xff,sizeof entry);
                entry[7]=(uint16_t)(phase^1);
                if (ndStart(s,9) || ndPoll(s,e) || memcmp(want,state,sizeof state)) return __LINE__;
                entry[0]=(uint16_t)i; entry[1]=0xabcd;
                entry[4]=(uint16_t)next; entry[5]=(uint16_t)q; entry[6]=(uint16_t)cid;
                entry[7]=(uint16_t)(phase | (sc<<1) | (sct<<9) | (sc ? 0xc000 : 0));
                if (ndPoll(s,e)!=((cq<<32)|next)) return __LINE__;
                want[0]=0; want[4]=next; want[5]=(i+1)%128<64;
                want[7]=sc; want[8]=sct; want[9]=0xabcd0000u+i;
                if (ndPoll(s,e) || memcmp(want,state,sizeof state)) return __LINE__;
            }
        }
        for (unsigned field=4; field<=6; ++field) {
            if (ndInit(s,q,4)!=1 || ndStart(s,123)!=(((4096+8*q)<<32)|1)) return __LINE__;
            entry[4]=1; entry[5]=(uint16_t)q; entry[6]=123; entry[7]=1;
            memcpy(before,state,sizeof state); before[0]=2;
            entry[field]^=1;
            if (ndPoll(s,e) || memcmp(before,state,sizeof state)) return __LINE__;
            entry[field]^=1;
            if (ndPoll(s,e) || ndStart(s,124) || memcmp(before,state,sizeof state)) return __LINE__;
        }
    }
    return 0;
}
