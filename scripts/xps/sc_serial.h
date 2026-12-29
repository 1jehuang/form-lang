/* Common adapter for synthetic and read-only firmware guests. Each call
 * models fresh ownership, one ordered prior list and one stable IRQ sample
 * where specified. It neither opens a device nor supplies real NVM data. */
extern uint64_t scDispatch(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scDispatch");

static int scSerial(uint8_t *a, uint64_t epoch, uint64_t dma, const void *sku,
                    const void *first, size_t n1, const void *second, size_t n2,
                    const uint32_t *phy, unsigned fault) {
    const uint64_t p=(uintptr_t)a, gp=0x08300040;
    /* High byte: routing/ACK/rearm list first. Low byte: context or doorbell. */
    const uint16_t counts[]={0x1400,4,2,0x200,1,0x100,0x301,0x101,0x100,1,0x100,0x100};
    const uint8_t phases[]={1,2,3,3,4,4,5,6,7,9,10,11};
    const uint8_t irq[]={3,3,3,3,3,4,5,6,9,9,10,0};
    uint64_t line[]={15,0,1}, rx[]={0,0,0};
    uint32_t alive[40]={156,0x80000001,0xcafe}, cal[]={8,0x80000cfe,0};
    uint32_t init[]={4,0x203}, ack[]={4,0x1016a}, finish[]={4,0x80000004};
    memcpy(alive+31,sku,12);
    unsigned fail=12;
    switch (fault) {
        case 13: line[2]|=128; fail=3; break;        /* ALIVE with kill */
        case 14: line[0]=0; fail=3; break;          /* wrong vector */
        case 15: rx[1]=1; fail=6; break;            /* Q0 did not auto-clear */
        case 16: fail=6; break;                     /* empty notification */
        case 17: fail=6; break;                     /* two pending loans */
        case 18: cal[2]=1; fail=7; break;
        case 19: init[1]|=1<<16; fail=8; break;    /* next sequence */
        case 20: ack[1]=finish[1]; fail=10; break;  /* early INIT_COMPLETE */
        case 21: finish[1]=4; fail=11; break;
        case 22: fail=0; break;                     /* shared layout */
    }
    const uint64_t mask[]={0x100002804,0xffd4fffe,0x10000280c,0x93fffe10,0x100002810,1};
    const uint64_t w1c[]={0x100002800,0,0x100002808,1};
    const uint64_t bell[]={0x100000460,0x02000040}, rearm[]={0x100002810,0x8000};
    const uint64_t list[]={dma+0x89000,dma+0x8a000,0}, pnvm[]={dma+0x88000,n1+n2};
    const uint64_t request[]={0x400a05c04,0x100000};
    const uint32_t cmd[]={0x203,4,4}, post[]={0x460,1,1,0};
    const uint32_t phycmd[]={0x1016a,28,phy[0],phy[1],phy[2],0,0,0,0};
    const uint32_t next[]={0x460,1,2,0};
    const uint64_t tfd[]={((dma+0xb040)<<32)|0x140002,((dma+0xb054)<<48)|(16ULL<<32),
                          (dma+0xb054)>>16};
    const uint64_t loans=UINT64_C(0x8000000000000407);
    for (unsigned i=0;i<12;++i) {
        uint64_t ready=i<9 ? 0x1f1f : 0x11f1f;
        uint64_t arg=i==0 ? (fault==22 ? 15 : 16) : 0;
        if (i==3) arg=(uintptr_t)line;
        if (i==6 || i==7 || i==8 || i==10 || i==11) arg=(uintptr_t)rx;
        if (i==6 && fault!=16) scComplete(a,0,64,alive,sizeof alive);
        if (i==7 || (fault==17 && i==6)) scComplete(a,1,11,cal,sizeof cal);
        if (i==8) scComplete(a,2,1,init,sizeof init);
        if (i==10) scComplete(a,3,2,ack,sizeof ack);
        if (i==11) scComplete(a,4,3,finish,sizeof finish);
        if (fault==i+1) { ready^=i<9 ? 0x1000 : 0x10000; fail=i; }
        uint8_t before[608];
        memcpy(before,a+0xd000,sizeof before);
        if (scDispatch(p,epoch+1,i,ready,gp,arg) || scDispatch(p,epoch,i+1,ready,gp,arg) ||
            memcmp(before,a+0xd000,sizeof before)) return __LINE__;
        if (i==fail) {
            /* Retain the controller-only bad record and rights cases. */
            uint64_t n=scDispatch(p,epoch,i,ready,gp,arg);
            if (n || a[0xd000] || a[0xd088]!=i || scDispatch(p,epoch,i,ready,gp,arg))
                return __LINE__;
            if ((fault==16 || fault==17) &&
                (a[0x39018] || memcmp(a+0xd120,before+0x120,320))) return __LINE__;
            return 0;
        }
        int err=scBatch(a,epoch,i,dma,counts[i]);
        if (err) return 1000+100*i+err;
        if (a[0xd000]!=phases[i] || a[0xd100]!=irq[i] ||
            a[0xd088]!=i+1 || scDispatch(p,epoch,i,ready,gp,arg)) return __LINE__;
        uint8_t *d=a+0xd120, *s=a+0xd040;
        if (i==3 && memcmp(d,w1c,sizeof w1c)) return __LINE__;
        if (i==4 && memcmp(s,bell,sizeof bell)) return __LINE__;
        if (i==5 && memcmp(d,rearm,sizeof rearm)) return __LINE__;
        if (i==6 && (memcmp(d,mask,sizeof mask) || memcmp(s,request,sizeof request) ||
            memcmp(a+0x1010,pnvm,sizeof pnvm) || memcmp(a+0x88000,list,sizeof list) ||
            memcmp(a+0x89000,first,n1) || memcmp(a+0x8a000,second,n2))) return __LINE__;
        if (i>=7 && i!=9 && memcmp(d,mask+4,16)) return __LINE__;
        if (i==7 && (memcmp(s,post,sizeof post) || memcmp(a+0xb000,cmd,sizeof cmd)))
            return __LINE__;
        if (i==9 && (memcmp(s,next,sizeof next) || memcmp(a+0xb040,phycmd,sizeof phycmd) ||
            memcmp(a+0x3100,tfd,sizeof tfd))) return __LINE__;
    }
    const uint64_t retired=0x200020002;
    if (fault || memcmp(a+0xd038,&retired,8) || memcmp(a+0x39010,&loans,8) ||
        a[0x39018]!=5 || a[0x3901a]!=69 || scDispatch(p,epoch,12,0x11f1f,gp,0))
        return __LINE__;
    return 0;
}
