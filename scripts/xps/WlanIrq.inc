/* Disposable guest only. Synthetic vector indices and stable snapshots. */
extern uint64_t scIrqOpen(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_scIrqOpen");
extern uint64_t scIrqTake(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scIrqTake");
extern uint64_t scIrqDone(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_5_scIrqDone");

/* An active refusal may only poison the phase. In particular no fresh
 * action may be recorded on top of the last consumed list. */
static int scIrqRefused(const uint64_t *d, int done, uint64_t rights,
                        uint64_t a, uint64_t b, uint64_t c) {
    uint64_t copy[45];
    memcpy(copy,d,sizeof copy);
    uint64_t p=(uintptr_t)copy;
    uint64_t rc=done ? scIrqDone(p,9,rights,a,b) : scIrqTake(p,9,rights,a,b,c);
    return !rc && !copy[0] && !memcmp(copy+1,d+1,44*sizeof *d);
}

static int testWlanIrq(void) {
    /* Linux v7.3.6 iwl-csr.h, causes_list_common + causes_list_bz.
     * Derive byte addresses and inverted masks independently by bit. */
    const uint8_t fbits[]={16,17,19,21};
    const uint8_t hbits[]={0,1,2,3,6,7,8,26,27,29,30,5};
    uint32_t fh=1, hw=0;
    struct action { uint32_t offset, operation; uint64_t value; };
    struct action setup[20]={{0xa05c00,4,1u<<25},{0x2880,5,0}};
    for (size_t i=0;i<sizeof fbits;++i) {
        setup[2+i]=(struct action){0x2890+fbits[i]-16,5,128|15};
        fh|=1u<<fbits[i];
    }
    for (size_t i=0;i<sizeof hbits;++i) {
        setup[6+i]=(struct action){0x2890+hbits[i]+16,5,128|15};
        hw|=1u<<hbits[i];
    }
    setup[18]=(struct action){0x280c,1,~1u};
    setup[19]=(struct action){0x2804,1,~fh};
    const struct action ack[]={{0x2800,1,0},{0x2808,1,1}};
    const struct action line={0x2810,1,1u<<15};
    const struct action live[]={{0x2804,1,~fh},{0x280c,1,~hw},{0x2810,1,1}};
    const uint8_t phases[]={3,4,5,6,9,10,0}, results[]={1,2,3,4,3,4};
    uint64_t d[45]={[44]=0xbadcafe}, expect[45]={[44]=0xbadcafe}, p=(uintptr_t)d;
    if (scIrqOpen(0,9,31,16) || scIrqOpen(p,0,31,16) || scIrqTake(0,9,31,15,0,1) ||
        scIrqDone(0,9,31,3,1)) return __LINE__;
    for (unsigned n=0;n<=32;++n) {
        if (n!=16 && scIrqOpen(p,9,31,n)) return __LINE__;
        if (n!=31 && scIrqOpen(p,9,n,16)) return __LINE__;
    }
    if (memcmp(d,expect,sizeof d) || scIrqOpen(p,9,31,16)!=20) return __LINE__;
    expect[0]=3;
    expect[1]=9;
    memcpy(expect+4,setup,sizeof setup);
    if (scIrqOpen(p,10,31,16) || memcmp(d,expect,sizeof d)) return __LINE__;
    for (size_t i=0;i<sizeof results;++i) {
        unsigned phase=phases[i], rc=results[i], vector=i ? 0 : 15, cause=!i;
        if (scIrqTake(p,8,31,vector,0,cause) || scIrqTake(p,0,31,vector,0,cause) ||
            memcmp(d,expect,sizeof d) || !scIrqRefused(d,1,31,phase,rc,0)) return __LINE__;
        for (unsigned n=0;n<=32;++n) {
            if (n!=vector && !scIrqRefused(d,0,31,n,0,cause)) return __LINE__;
            if (n!=31 && !scIrqRefused(d,0,n,vector,0,cause)) return __LINE__;
        }
        /* Includes FH_ERR, RF/CT kill, SW_ERR_BZ, HW_ERR, TOP_FATAL,
         * masked queue causes, missing ALIVE and out-of-width inputs. */
        for (unsigned bit=0;bit<64;++bit) {
            uint64_t change=1ULL<<bit;
            if (!scIrqRefused(d,0,31,vector,change,cause) ||
                !scIrqRefused(d,0,31,vector,0,cause^change)) return __LINE__;
        }
        if (!scIrqRefused(d,0,31,vector,~0u,~0u) ||
            scIrqTake(p,9,31,vector,0,cause)!=(i ? 2u : 1u)) return __LINE__;
        if (!i) memcpy(expect+4,ack,sizeof ack);
        expect[2]=1;
        if (memcmp(d,expect,sizeof d) || !scIrqRefused(d,0,31,vector,0,cause) ||
            scIrqDone(p,8,31,phase,rc) || scIrqDone(p,0,31,phase,rc) ||
            memcmp(d,expect,sizeof d)) return __LINE__;
        for (unsigned n=0;n<=32;++n) {
            if (n!=phase && !scIrqRefused(d,1,31,n,rc,0)) return __LINE__;
            if (n!=rc && !scIrqRefused(d,1,31,phase,n,0)) return __LINE__;
            if (n!=31 && !scIrqRefused(d,1,n,phase,rc,0)) return __LINE__;
        }
        if (scIrqDone(p,9,31,phase,rc)!=(phase==4 ? 3u : 1u)) return __LINE__;
        expect[0]=phases[i+1];
        expect[2]=0;
        if (phase==4) memcpy(expect+4,live,sizeof live);
        else memcpy(expect+4,i ? live+2 : &line,sizeof line);
        if (memcmp(d,expect,sizeof d) || !scIrqRefused(d,1,31,phase,rc,0)) return __LINE__;
    }
    if (scIrqTake(p,9,31,0,0,0) || scIrqOpen(p,10,31,16) || memcmp(d,expect,sizeof d))
        return __LINE__;
    /* Only an explicitly armed NVM completion can follow the boot gate. */
    for (unsigned phase=11;phase<=14;++phase) {
        d[0]=phase;
        if (phase!=12) {
            if (!scIrqRefused(d,0,31,0,0,0)) return __LINE__;
        } else if (!scIrqRefused(d,0,31,15,0,0) || scIrqTake(p,9,31,0,0,0)!=2 ||
                   !scIrqRefused(d,1,31,phase,3,0) || scIrqDone(p,9,31,phase,4)!=1 ||
                   d[0] || d[2] || memcmp(d+4,live+2,sizeof line)) return __LINE__;
    }
    return 0;
}
