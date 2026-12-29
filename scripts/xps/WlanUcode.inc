/* Synthetic little-endian records only. Run in a disposable x64 guest. */
static int testWlanUcode(void) {
    extern uint64_t scUcode(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_scUcode");
    extern uint64_t scVersion(uint64_t,uint64_t,uint64_t) __asm__("fk_3_scVersion");
    static const uint32_t image[] = {
        [1]=0x0a4c5749, [18]=107, 0x12345678,
        [22]=36,12,107,0x12345678,0,   /* FW_VERSION */
        27,4,2,
        48,12,0x09050302,0x07060102,0, /* same command, different groups */
        0x1234,1,0xabcdef00,            /* unknown, 3 bytes of padding */
        19,8,0x8000,0x11111111,
        52,8,0x22222222,0x33333333,     /* IML interleaved with SEC_RT */
        19,8,0xffffcccc,0,
        19,12,0x10000,0x44444444,0x55555555,
        19,8,0xaaaabbbb,0,
        19,8,0xffffffff,0x66666666,
        30,8,1,0x02000001,             /* fragmented PNVM + FW reset handshake */
        74,8,0,0                       /* embedded payload opaque here */
    };
    const uint64_t expected[] = {1,1,1,176,8,128,12,276,164,4,212,8,248,4};
    static uint32_t fw[10240];
    uint64_t storage[396], *out=storage+1;
    uint64_t p=(uintptr_t)fw, dst=(uintptr_t)out;
    const size_t n=sizeof image, cap=sizeof expected, words=n/4;
    const uint64_t marker=UINT64_C(0xa5a5a5a5a5a5a5a5);
    memcpy(fw,image,n);
    memset(storage,0xa5,sizeof storage);
    if (scUcode(p,n,dst,cap)!=3 || memcmp(expected,out,cap) || memcmp(fw,image,n) ||
        storage[0]!=marker || out[14]!=marker) return __LINE__;
    uint64_t cmds=p+out[5];
    if (scVersion(cmds,12,0x302)!=0x10905 || scVersion(cmds,12,0x102)!=0x10706 ||
        scVersion(cmds,12,0)!=0x10000 || scVersion(cmds,12,2) || scVersion(cmds,8,0) ||
        scVersion(cmds,11,0x302) || scVersion(cmds,0,0) || scVersion(cmds,4100,0x302) ||
        scVersion(cmds,12,0x10302) || scVersion(0,12,0) || scVersion(UINT64_MAX-1,4,0))
        return __LINE__;
    /* The PNVM record is last, so no prefix is complete. */
    for (size_t size=0; size<n; ++size)
        if (scUcode(p,size,dst,cap)) return __LINE__;
    if (scUcode(0,n,dst,cap) || scUcode(p,n,0,cap) || scUcode(p,n,p,cap) ||
        scUcode(p,n,p+n-1,cap) || scUcode(p,8388609,dst,cap) || scUcode(p,n,dst,63) ||
        scUcode(UINT64_MAX-87,n,dst,cap) || scUcode(p,n,UINT64_MAX-63,cap) ||
        memcmp(fw,image,n)) return __LINE__;
    memset(storage,0xa5,sizeof storage);
    if (scUcode(p,n,dst,cap-1) || out[12]!=marker || out[13]!=marker) return __LINE__;

    /* Wrong profile, conflicting version, missing metadata/run, duplicate
       key, mixed formats, misaligned sizes, malformed or reversed splits. */
    static const uint32_t bad[][2] = {
        {0,1},{1,0},{18,108},{19,0},{22,0},{23,11},{24,106},{25,0},{26,1},
        {27,0},{28,3},{29,1},{30,0},{31,11},{34,0xcccc0302},{36,0xffffffff},
        {38,0},{38,1},{38,2},{38,24},{39,7},{40,0xffffcccc},
        {42,0},{43,7},{46,0},{48,0xaaaabbbb},{49,1},{50,0},{51,11},
        {55,0},{57,0xffffcccc},{58,1},{59,0},{61,0xaaaabbbb},{63,0},{64,7},{65,0},{65,2},
        {66,0},{66,1},{66,0x02000000},{66,0x01000001},{67,0},{68,7}
    };
    for (size_t i=0; i<sizeof bad/sizeof bad[0]; ++i) {
        fw[bad[i][0]]=bad[i][1];
        if (scUcode(p,n,dst,cap)) return __LINE__;
        fw[bad[i][0]]=image[bad[i][0]];
    }
    static const size_t singleton[]={22,27,30,42,63,67};
    for (size_t i=0; i<sizeof singleton/sizeof singleton[0]; ++i) {
        size_t at=singleton[i], length=image[at+1]+8;
        memcpy(fw+words,image+at,length);
        if (scUcode(p,n+length,dst,cap)) return __LINE__;
    }
    /* Unrelated capability words don't satisfy or invalidate word 1. */
    memcpy(fw+words,image+63,16);
    fw[words+2]=2;
    if (scUcode(p,n+16,dst,cap)!=3 || memcmp(expected,out,cap)) return __LINE__;
    fw[words]=0x1234;
    fw[words+1]=1;
    for (size_t more=1; more<12; ++more)
        if (scUcode(p,n+more,dst,cap)) return __LINE__;
    if (scUcode(p,n+12,dst,cap)!=3) return __LINE__;
    fw[words+1]=0xffffffff;
    if (scUcode(p,n+8,dst,cap)) return __LINE__;
    /* Twelve records in image. Empty unknown TLVs must still cost fuel. */
    memset(fw+words,0,sizeof fw-n);
    size_t full=n+(4096-12)*8;
    if (scUcode(p,full,dst,cap)!=3 || scUcode(p,full+8,dst,cap)) return __LINE__;

    /* Resize one record at a time, preserving the suffix and exact framing. */
    static const size_t sizes[][2]={{38,32772},{42,32768},{30,4096}};
    for (size_t i=0; i<3; ++i) {
        size_t at=sizes[i][0], old=image[at+1];
        for (size_t j=0; j<3; ++j) {
            size_t len=j==2 ? 0 : sizes[i][1]+4*j;
            memcpy(fw,image,4*(at+2));
            fw[at+1]=len;
            for (size_t k=0; k<len/4; ++k) fw[at+2+k]=k;
            memcpy(fw+at+2+len/4,image+at+2+old/4,n-4*(at+2)-old);
            if (scUcode(p,n-old+len,dst,cap)!=(j==0 ? 3 : 0)) return __LINE__;
            if (j==0 && (out[9]!=(i==0 ? 32768 : 4) || out[4]!=(i==1 ? 32768 : 8) ||
                         out[6]!=(i==2 ? 4096 : 12))) return __LINE__;
        }
    }
    /* 64 entries in every run consume exactly 3136 bytes. Give a 65th
       room in scratch so it is the per-run bound that must reject it. */
    memcpy(fw,image,38*4);
    memcpy(fw+38,image+42,16);
    memcpy(fw+42,image+63,32);
    for (unsigned extra=0; extra<=3; ++extra) {
        size_t at=50;
        for (unsigned run=0; run<3; ++run) {
            if (run) {
                memcpy(fw+at,image+(run==1 ? 46 : 55),16);
                at+=4;
            }
            for (unsigned i=0; i<64+(extra==run+1); ++i) {
                memcpy(fw+at,image+38,16);
                at+=4;
            }
        }
        memset(storage,0xa5,sizeof storage);
        if (scUcode(p,at*4,dst,extra ? 3152 : 3136)!=(extra ? 0 : 192)) return __LINE__;
        if (storage[0]!=marker || out[392]!=marker) return __LINE__;
        if (!extra) {
            if (out[0]!=64 || out[1]!=64 || out[2]!=64) return __LINE__;
            for (unsigned i=0; i<192; ++i)
                if (out[8+2*i]!=212+16*(i+i/64) || out[9+2*i]!=4) return __LINE__;
            if (scUcode(p,at*4,dst,3135)) return __LINE__;
        }
    }
    return 0;
}
