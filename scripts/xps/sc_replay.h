/* Guest-only hardware model. Trigger behavior with synthetic MSI-X and
 * RFH completions, never by reading a live ring or executing firmware.
 * Compare both calibration payloads against caller-supplied source bytes. */
extern uint64_t scKick(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scKick");
extern uint64_t scEvent(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_5_scEvent");

static void scComplete(uint8_t *a, unsigned idx, uint32_t id, const void *p, size_t n) {
    uint16_t head=idx+1;
    memcpy(a+0x40000+(id-1)*4096,p,n);
    memcpy(a+0x30000+idx*4,&id,4);
    memcpy(a+0x38000,&head,2);
}

static int scEpisode(uint8_t *a, uint64_t epoch, uint64_t dma, const void *sku,
                     const void *first, size_t n1, const void *second, size_t n2, int fault) {
    uint64_t arena=(uintptr_t)a, s=arena+0xd000, gp=0x08300040;
    uint32_t alive[40]={156,0x80000001,0xcafe}, calibration[]={8,0x80000cfe,0};
    uint32_t reply[]={4,0x0203};
    if (scKick(s,epoch,1,31,gp,0)!=4 || scKick(s,epoch,2,31,gp,0)!=2 ||
        scKick(s,epoch,3,31,gp,1)!=1 || scEvent(arena,epoch,4,31,gp)!=1)
        return __LINE__;
    memcpy(alive+31,sku,12);
    switch (fault) {
        case 1: alive[0]--; break;                  /* short ALIVE */
        case 2: alive[1]^=0x80000000; break;        /* solicited */
        case 3: alive[2]=0xdead; break;             /* boot fault */
        case 4: alive[2]|=0x10000; break;           /* RF kill */
        case 5: alive[33]^=1; break;                /* SKU mismatch */
        case 6: alive[37]=1; break;                 /* IMR */
    }
    scComplete(a,0,64,alive,sizeof alive);
    if (scEvent(arena,epoch+1,4,31,gp) || scEvent(arena,epoch,5,31,gp)) return __LINE__;
    uint64_t r=scEvent(arena,epoch,4,31,gp);
    if (fault>=1 && fault<=6) {
        const uint8_t zero[12]={0};
        if (r || a[0xd000] || memcmp(a+0x1010,zero,sizeof zero) ||
            scEvent(arena,epoch,4,31,gp)) return __LINE__;
        return 0;
    }
    uint64_t pnvm[]={dma+0x88000,n1+n2}, list[]={dma+0x89000,dma+0x8a000,0};
    const uint32_t door[]={0xa05c04,4,0x100000,0};
    if (r!=2 || a[0xd000]!=5 || memcmp(a+0x1010,pnvm,16) ||
        memcmp(a+0x88000,list,sizeof list) || memcmp(a+0x89000,first,n1) ||
        memcmp(a+0x8a000,second,n2) || memcmp(a+0xd040,door,sizeof door)) return __LINE__;
    if (fault==7) calibration[2]=1;
    if (fault==8) calibration[1]^=0x100;
    scComplete(a,1,fault==9 ? 64 : 11,calibration,sizeof calibration);
    r=scEvent(arena,epoch,5,fault==10 ? 15 : 31,gp);
    if (fault>=7 && fault<=10) return r || a[0xd000] || a[0x3000] ? __LINE__ : 0;
    const uint32_t cmd[]={0x203,4,4}, kick[]={0x460,1,1,0};
    const uint32_t tfd[]={0xc0001,(uint32_t)dma+0xb000,0};
    if (r!=3 || a[0xd000]!=6 || memcmp(a+0xd040,kick,sizeof kick) ||
        memcmp(a+0x3000,tfd,sizeof tfd) || memcmp(a+0xb000,cmd,sizeof cmd)) return __LINE__;
    if (fault==11) reply[1]|=0x10000;
    if (fault==12) reply[1]|=0x80000000;
    scComplete(a,2,1,reply,sizeof reply);
    r=scEvent(arena,epoch,6,31,fault==13 ? gp^(1<<27) : gp);
    if (fault>=11) return r || a[0xd000] || a[0xd038] ? __LINE__ : 0;
    const uint32_t retired[]={0x00010001,2};
    const uint64_t loans=UINT64_C(0x8000000000000401);
    if (r!=4 || a[0xd000]!=7 || memcmp(a+0xd038,retired,8) ||
        memcmp(a+0x39010,&loans,8) || scEvent(arena,epoch,6,31,gp) ||
        scEvent(arena,epoch,7,31,gp)) return __LINE__;
    return 0;
}
