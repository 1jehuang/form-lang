/* Disposable guest only. Synthetic post-INIT arena slice, not executable
 * firmware. Fields of interest appear after an 88-byte placeholder. */
static int testWlanPhy(void) {
    extern uint64_t scPhy(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
        __asm__("fk_6_scPhy");
    static const uint32_t sample[]={
        [22]=48,12,0x04050003,0x0003016a,0x06060107,
        [27]=0x4321,1,0xbeeffeed,                  /* unknown, padded */
        [30]=22,12,0,0x12345678,0x9abcdef0,        /* REGULAR flow, event */
        [35]=23,4,0x80330142
    };
    static uint32_t fw[8300];
    static _Alignas(4096) uint64_t arena[0x80000/8];
    uint8_t *a=(uint8_t *)arena;
    uint64_t *s=arena+0xd000/8, *dir=arena+0xe000/8, *queue=arena+0x39000/8;
    const uint64_t addr=(uintptr_t)a, epoch=9, gp=0x08300040;
    const uint64_t idle=UINT64_C(0x200010001), pending=UINT64_C(0x100020001);
    const uint64_t retired=UINT64_C(0x200020002);
    const size_t words=sizeof sample/4;
    memcpy(fw,sample,sizeof sample);
    memset(a+0x3000,0xa5,0xa000);
    s[0]=7; s[1]=epoch; s[2]=0x200000; s[3]=(uintptr_t)fw; s[4]=sizeof sample;
    s[7]=idle; s[8]=UINT64_C(0x100000460); s[9]=1; s[10]=0xb00;
    dir[5]=24*4; dir[6]=12;
    if (scPhy(0,epoch,7,31,gp,1) || scPhy(addr,epoch+1,7,31,gp,1) ||
        scPhy(addr,epoch,8,31,gp,1) || scPhy(addr,epoch,9,31,gp,1) || s[0]!=7)
        return __LINE__;
    /* Wrong cmd/group/version, unexpected INIT record, overflow, wrong
       lengths, missing calibration, other image, missing or narrowed SKU. */
    static const uint32_t invalid[][2]={
        {25,0x0003016b},{25,0x0003006a},{25,0x0002016a},{25,0x0103016a},
        {24,0x01000004},{26,0x01000104},{28,0xffffffff},{30,0},{31,11},
        {32,1},{35,0},{36,3},{37,0x80310142},{37,0x80130142}
    };
    for (size_t i=0;i<sizeof invalid/sizeof *invalid;++i) {
        unsigned at=invalid[i][0];
        fw[at]=invalid[i][1]; s[0]=7;
        if (scPhy(addr,epoch,7,31,gp,1) || s[0]) return __LINE__;
        fw[at]=sample[at];
    }
    for (size_t n=0;n<sizeof sample;++n) {
        s[0]=7; s[4]=n;
        if (scPhy(addr,epoch,7,31,gp,1) || s[0]) return __LINE__;
    }
    for (unsigned at=30;at<=35;at+=5) {
        size_t size=8+sample[at+1];
        memcpy(fw+words,sample+at,size);
        s[0]=7; s[4]=sizeof sample+size;
        if (scPhy(addr,epoch,7,31,gp,1) || s[0]) return __LINE__;
    }
    memset(fw+words,0,sizeof fw-sizeof sample);
    /* Four records in the sample. Empty records also consume scan fuel. */
    const size_t full=sizeof sample+8*(4096-4);
    s[0]=7; s[4]=full+8;
    if (scPhy(addr,epoch,7,31,gp,1) || s[0]) return __LINE__;
    s[4]=sizeof sample;
    for (unsigned fault=0;fault<12;++fault) {
        s[0]=7; s[7]=idle; s[2]=0x200000; dir[5]=24*4; dir[6]=12;
        uint64_t neutral=1, ready=31, sampleGp=gp;
        switch (fault) {
            case 0: neutral=0; break;
            case 1: neutral=2; break;
            case 2: ready=15; break;
            case 3: sampleGp^=1<<27; break;
            case 4: s[7]^=1; break;
            case 5: s[7]^=1<<16; break;
            case 6: s[7]=pending; break;
            case 7: s[2]=0; break;
            case 8: s[2]+=4096; break;
            case 9: s[2]=0x3fe00000; break;
            case 10: dir[5]=UINT64_MAX; break;
            case 11: dir[6]=sizeof sample; break;
        }
        uint64_t before=s[7];
        if (scPhy(addr,epoch,7,ready,sampleGp,neutral) || s[0] || s[7]!=before || s[9]!=1)
            return __LINE__;
    }
    for (size_t i=0x3000;i<0xd000;++i) if (a[i]!=0xa5) return __LINE__;

    /* Every admissible base. Derive the TB source from the ring geometry,
       not from a generated descriptor. Check padding and adjacent slots. */
    dir[6]=12;
    const uint32_t cmd[]={0x1016a,28,0x80330142,0x12345678,0x9abcdef0,0,0,0,0};
    const uint32_t door[]={0x460,1,2,0};
    for (uint64_t dma=0x200000;dma<=0x3fc00000;dma+=0x200000) {
        uint64_t first=dma+0x3000+128*256+64, second=first+20;
        uint8_t desc[256]={2,0,20,[12]=16};
        memcpy(desc+4,&first,8); memcpy(desc+14,&second,8);
        s[0]=7; s[7]=idle; s[2]=dma; s[4]=dma==0x200000 ? full : sizeof sample;
        if (scPhy(addr,epoch,7,31,gp,1)!=2 || s[0]!=9 || s[7]!=pending ||
            memcmp(s+8,door,sizeof door) || s[10]!=0xb00 ||
            memcmp(a+0x3100,desc,sizeof desc) || memcmp(a+0xb040,cmd,sizeof cmd) ||
            a[0x30ff]!=0xa5 || a[0x3200]!=0xa5 || a[0xb03f]!=0xa5 || a[0xb064]!=0xa5)
            return __LINE__;
    }
    /* Make sure both trigger words and the SKU come from the TLVs even
       when reordered, rather than the version table or a fixed offset. */
    memcpy(fw+30,sample+35,12); memcpy(fw+33,sample+30,20);
    fw[32]=0x00330026; fw[36]=17; fw[37]=23;
    const uint32_t other[]={0x00330026,17,23};
    s[0]=7; s[7]=idle;
    if (scPhy(addr,epoch,7,31,gp,1)!=2 || memcmp(a+0xb048,other,sizeof other)) return __LINE__;

    /* First three simulated loans consumed IDs 1..3. Try each header bit
       independently: every solicited bit matters. For INIT accept group 1
       as well as 0 and ignore only the low 15 unsolicited sequence bits. */
    for (unsigned trial=0;trial<=79;++trial) {
        uint32_t reply[]={4,0x0001016a,0xcccccccc}, done[]={4,0x80000004,0xdddddddd};
        uint32_t cd[]={64,4};
        unsigned stop=0;
        uint64_t ackReady=31, finalGp=gp, finalNeutral=1;
        if (trial<32) {
            reply[1]^=1u<<trial; stop=9;
        } else if (trial<64) {
            unsigned bit=trial-32;
            done[1]^=1u<<bit;
            if (bit!=8 && (bit<16 || bit==31)) stop=10;
        } else switch (trial) {
            case 64: break;                             /* ordinary exchange */
            case 65: done[0]=reply[0]=8; break;        /* opaque payloads */
            case 66: reply[0]=3; stop=9; break;
            case 67: reply[0]=0x10004; stop=9; break;
            case 68: reply[1]=done[1]; stop=9; break;  /* premature INIT */
            case 69: cd[0]|=0x10000; stop=9; break;    /* fragment */
            case 70: cd[0]=3; stop=9; break;           /* recycled ID */
            case 71: ackReady=15; stop=9; break;
            case 72: stop=9; break;                    /* not pending */
            case 73: done[0]=4093; stop=10; break;
            case 74: done[0]=0x4004; stop=10; break;
            case 75: done[1]=reply[1]; stop=10; break; /* duplicate reply */
            case 76: cd[1]=cd[0]; stop=10; break;
            case 77: finalGp|=1<<24; stop=10; break;
            case 78: finalNeutral=0; stop=10; break;
            case 79: stop=10; break;                   /* still pending */
        }
        s[0]=7; s[7]=idle;
        queue[0]=s[2]+0x40000; queue[1]=~UINT64_C(7); queue[2]=7;
        queue[3]=UINT64_C(0x100430003);                /* ready, wp=67, rp=3 */
        a[0x38000]=3;
        memcpy(a+0x3000c,cd,sizeof cd);
        memcpy(a+0x7f000,reply,sizeof reply);
        memcpy(a+0x43000,done,sizeof done);
        if (scPhy(addr,epoch,7,31,gp,1)!=2 || scPhy(addr,epoch,7,31,gp,1) ||
            scPhy(addr,epoch,9,31,gp,1)!=1 || s[0]!=9 || s[7]!=pending) return __LINE__;
        a[0x38000]=4;
        if (trial==72) s[7]=idle;
        if (scPhy(addr,epoch+1,9,31,gp,1) || scPhy(addr,epoch,10,31,gp,1)) return __LINE__;
        uint64_t before=s[7], rc=scPhy(addr,epoch,9,ackReady,gp,1);
        if (stop==9) {
            if (rc || s[0] || s[7]!=before || queue[2]!=7) return __LINE__;
            continue;
        }
        if (rc!=3 || s[0]!=10 || s[7]!=retired || queue[2]!=UINT64_C(0x8000000000000007) ||
            scPhy(addr,epoch,9,31,gp,1) || scPhy(addr,epoch,10,31,gp,1)!=1) return __LINE__;
        a[0x38000]=5;
        if (trial==79) s[7]=pending;
        before=s[7]; rc=scPhy(addr,epoch,10,31,finalGp,finalNeutral);
        if (stop==10) {
            if (rc || s[0] || s[7]!=before || queue[2]!=UINT64_C(0x8000000000000007))
                return __LINE__;
            continue;
        }
        const uint64_t returned[]={64,s[2]+0x7f000,4,s[2]+0x43000};
        if (rc!=4 || s[0]!=11 || s[7]!=retired || queue[2]!=UINT64_C(0x800000000000000f) ||
            queue[3]!=UINT64_C(0x100450005) || memcmp(a+0x10000+67*16,returned,sizeof returned) ||
            scPhy(addr,epoch,10,31,gp,1) || scPhy(addr,epoch,11,31,gp,1) || s[0]!=11)
            return __LINE__;
    }
    return 0;
}
