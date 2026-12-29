/* Disposable guest RAM only. No device, real waits or physical DMA. */
extern uint64_t offOpen(uint64_t,uint64_t,uint64_t) __asm__("fk_3_scStopOpen");
extern uint64_t offStep(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scStopStep");
extern uint64_t offAccess(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scOff");

/* An exactly adjacent BAR. Compare the entire private control page and
 * aperture, including nonzero bytes on either side of the GP dword. */
static _Alignas(4096) uint64_t offRig[0x304000/8];
static uint64_t offShadow[0x5000/8];
static uint64_t *const offPage=offRig+0xd000/8, *const offCmd=offRig+0xd800/8;
static const uint64_t offBase=(uintptr_t)offRig, offBar=(uintptr_t)(offRig+0x300000/8);
static const uint64_t offEpoch=UINT64_C(0x10000004b);

static void offCopy(void) {
    memcpy(offShadow,offPage,0x1000);
    memcpy(offShadow+0x1000/8,(void *)offBar,0x4000);
}

static int offSame(void) {
    return !memcmp(offShadow,offPage,0x1000) && !memcmp(offShadow+0x1000/8,(void *)offBar,0x4000);
}

static int offDenied(uint64_t a, uint64_t e, uint64_t rights, uint64_t b, uint64_t n, uint64_t op) {
    offCopy();
    return !offAccess(a,e,rights,b,n,op) && offSame();
}

static int offMalformed(uint64_t *field, uint64_t word) {
    uint64_t save=*field;
    *field=word;
    int ok=offDenied(offBase,offEpoch,127,offBar,0x4000,offCmd[2]);
    *field=save;
    return ok;
}

/* Independent expected record after each action. Only the external wait
 * goes directly to scStopStep, never through the GP adapter. */
static int offTransfer(unsigned op, uint32_t word, unsigned next, unsigned stage,
                       unsigned left, uint32_t operand) {
    const uint64_t expected[]={0x24,operand,next,stage,left,offEpoch};
    if (offCmd[2]!=op || offCmd[1]!=(op==1 ? 0 : word)) return 0;
    if (op==1) memcpy((void *)(offBar+0x24),&word,4);
    offCopy();
    if (op==2) memcpy((uint8_t *)offShadow+0x1024,&word,4);
    memcpy(offShadow+0x800/8,expected,sizeof expected);
    uint64_t result=op==3 ? offStep(offBase,offEpoch,127,3,0x24,word) :
                            offAccess(offBase,offEpoch,127,offBar,0x4000,op);
    return result==next && offSame();
}

/* Fork the clean guest request. A real sample error must consume the
 * pending read and latch refusal, unlike a preflight rejection. */
static int offFault(uint32_t sample) {
    uint64_t saved[6], *s=offCmd;
    uint32_t gp;
    memcpy(&gp,(void *)(offBar+0x24),4);
    memcpy(saved,s,sizeof saved);
    if (!offTransfer(1,sample,0,s[3],s[4],0) ||
        !offDenied(offBase,offEpoch,127,offBar,0x4000,1) || offOpen(offBase,offEpoch,127)) return 0;
    memcpy(s,saved,sizeof saved);
    memcpy((void *)(offBar+0x24),&gp,4);
    return 1;
}

static int offGuards(void) {
    uint64_t *s=offCmd, a=offBase, e=offEpoch, b=offBar, n=0x4000, op=s[2];
    uint64_t high=UINT64_C(1)<<32;
    if (!offDenied(a,e,127,b,n,op==1 ? 2 : 1) || !offDenied(a,e-high,127,b,n,op) ||
        !offDenied(a,e,127+high,b,n,op) || !offMalformed(offPage+0xe00/8,2) ||
        !offMalformed(offPage+0xf08/8,b-4096) || !offMalformed(s+5,e-high) ||
        !offMalformed(s,0x20) || !offMalformed(s,0x25) || !offMalformed(s,0x24+high) ||
        !offMalformed(s+2,0) || !offMalformed(s+2,3) || !offMalformed(s+2,4) ||
        !offMalformed(s+2,op+high) || !offMalformed(s+3,0) || !offMalformed(s+3,3) ||
        !offMalformed(s+3,5) || !offMalformed(s+3,7) || !offMalformed(s+3,s[3]+high) ||
        !offMalformed(s+1,s[1]+high) || !offMalformed(s+4,s[4]+high)) return 0;
    for (unsigned bit=1;bit<=128;bit*=2)
        if (!offDenied(a,e,127^bit,b,n,op)) return 0;
    if (op==1) {
        if (!offMalformed(s+1,1) || !offFault(0xffffffff) || !offFault(0xa5a5a5af) ||
            !offFault(0x5a5a5a50) || !offFault(0x80)) return 0;
        return s[3]==2 ? offMalformed(s+4,0) && offMalformed(s+4,11) : offMalformed(s+4,1);
    }
    const unsigned bits[]={6,7,28,29,31};
    for (size_t i=0;i<sizeof bits/sizeof bits[0];++i)
        if (!offMalformed(s+1,s[1]^(1u<<bits[i]))) return 0;
    return offMalformed(s+3,2) && offMalformed(s+4,1);
}

static int testWlanOff(void) {
    uint64_t *c=offPage, *s=offCmd, a=offBase, e=offEpoch, b=offBar, n=0x4000;
    memset(c,0xc7,0x1000);
    memset(s,0,6*sizeof *s);
    memset((void *)b,0xa9,n);
    c[0]=0;
    c[1]=e;
    c[0xe00/8]=3;
    c[0xf00/8]=14;
    c[0xf08/8]=b;
    if (offOpen(a,e,127)!=1 || !offDenied(0,e,127,b,n,1) || !offDenied(a+8,e,127,b,n,1) ||
        !offDenied(0x7fffffd01000,e,127,b,n,1) || !offDenied(a,0,127,b,n,1) ||
        !offDenied(a,e,127,b+4,n,1) || !offDenied(a,e,127,b-4096,n,1) ||
        !offDenied(a,e,127,b,n-1,1) || !offDenied(a,e,127,b,n+1,1) ||
        !offMalformed(c,13) || !offMalformed(c+1,e+1) || !offMalformed(c+0xf00/8,13)) return __LINE__;
    for (unsigned serial=0;serial<=5;++serial)
        if (serial!=3 && !offMalformed(c+0xe00/8,serial)) return __LINE__;
    if (!offGuards() || !offTransfer(1,0x4c100441,2,1,0,0x6c100441) ||
        !offGuards() || !offTransfer(2,0x6c100441,1,2,10,0)) return __LINE__;

    /* Exhaust all ten samples without STATUS. Fork at the last credit
     * to also exercise the final possible hit and both long waits. */
    uint64_t last[6];
    for (unsigned left=10;left;--left) {
        if (left==1) memcpy(last,s,sizeof last);
        if (!offGuards() || !offTransfer(1,0x6c100441,3,2,left-1,10) ||
            !offDenied(a,e,127,b,n,3) || !offDenied(a,e,127,b,n,1) ||
            !offTransfer(3,10,left>1,2,left-1,left>1 ? 0 : 10)) return __LINE__;
    }
    if (!offDenied(a,e,127,b,n,1) || offOpen(a,e,127)) return __LINE__;
    memcpy(s,last,sizeof last);
    if (!offTransfer(1,0x7c100441,3,3,0,10000) || !offDenied(a,e,127,b,n,3) ||
        !offTransfer(3,10000,1,4,0,0)) return __LINE__;
    /* Fresh reset sample differs from poll. Preserve unrelated bits,
     * including RF state. Fork again with MAC_INIT already cleared. */
    if (!offGuards() || !offTransfer(1,0x34100040,2,4,0,0xb4100040) ||
        !offGuards() || !offTransfer(2,0xb4100040,3,5,0,10000) ||
        !offDenied(a,e,127,b,n,3) || !offTransfer(3,10000,1,6,0,0)) return __LINE__;
    memcpy(last,s,sizeof last);
    if (!offTransfer(1,0x0c000400,2,6,0,0x0c000400) ||
        !offTransfer(2,0x0c000400,4,6,0,0)) return __LINE__;
    memcpy(s,last,sizeof last);
    if (!offGuards() || !offTransfer(1,0x40,2,6,0,0) ||
        !offGuards() || !offTransfer(2,0,4,6,0,0)) return __LINE__;
    if (!offDenied(a,e,127,b,n,4) || !offDenied(a,e,127,b,n,2) || offOpen(a,e,127))
        return __LINE__;
    return 0;
}
