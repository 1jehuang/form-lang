/* Guest-only synthetic RAM, never a hardware mapping. WlanPower.inc supplies
   the independent Linux transcript and the actual iwpOpen/iwpStep ABI. */
extern uint64_t scClock(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scClock");

/* Guard page on either side. State can be immediately before or after BAR. */
static uint64_t clockRig[0x6000/8] __attribute__((aligned(4096)));
static uint64_t clockOracle[0x6000/8];
static const uint64_t clockEpoch = UINT64_C(0x100000061);
static const uint64_t clockBar = (uintptr_t)(clockRig + 0x1000/8);

/* Compare every byte, including the request itself and both canary pages. */
static int clockDenied(uint64_t p, uint64_t epoch, uint64_t rights,
                       uint64_t bar, uint64_t n, uint64_t op) {
    memcpy(clockOracle,clockRig,sizeof clockRig);
    return !scClock(p,epoch,rights,bar,n,op) && !memcmp(clockRig,clockOracle,sizeof clockRig);
}

static int clockMalformed(uint64_t *s, unsigned index, uint64_t word) {
    uint64_t saved = s[index];
    s[index] = word;
    int ok = clockDenied((uintptr_t)s,clockEpoch,15,clockBar,0x4000,s[2]);
    s[index] = saved;
    return ok;
}

/* Step a private control copy directly. Only the write case may change the
   expected BAR and then only one dword. Surrounding nonzero bytes also
   prevent a widened read from silently passing through iwpValue. */
static int clockTransfer(uint64_t *s, uint64_t op, uint32_t csr, uint32_t word, uint64_t next) {
    if (op == 1) memcpy((void *)(clockBar+csr),&word,4);
    memcpy(clockOracle,clockRig,sizeof clockRig);
    if (op == 2) memcpy((uint8_t *)clockOracle+0x1000+csr,&word,4);
    uint64_t control = (uintptr_t)(clockOracle+(s-clockRig));
    return iwpStep(control,clockEpoch,15,op,csr,word) == next &&
           scClock((uintptr_t)s,clockEpoch,15,clockBar,0x4000,op) == next &&
           !memcmp(clockRig,clockOracle,sizeof clockRig);
}

static int testWlanClock(void) {
    uint64_t b = clockBar, e = clockEpoch, n = 0x4000;
    memset(clockRig,0xb4,sizeof clockRig);
    const uint64_t overlap[] = {b-40,b,b+8,b+n-8};
    for (size_t i=0; i<sizeof overlap/sizeof overlap[0]; ++i) {
        uint64_t q = overlap[i];
        memset((void *)q,0,48);
        if (iwpOpen(q,e,15) != 1 || !clockDenied(q,e,15,b,n,1)) return __LINE__;
    }
    memset(clockRig,0xb4,sizeof clockRig);
    uint64_t *s = clockRig+0x1000/8-6, p = (uintptr_t)s;
    memset(s,0,48);
    if (iwpOpen(p,e,15) != 1) return __LINE__;
    s[5] = 0;
    if (!clockDenied(p,0,15,b,n,1)) return __LINE__;
    s[5] = e;
    memcpy((void *)(p-49),s,48);
    if (!clockDenied(0,e,15,b,n,1) || !clockDenied(p-49,e,15,b,n,1) ||
        !clockDenied(0x7fffffffffd8,e,15,b,n,1) || !clockDenied(p,e,14,b,n,1) ||
        !clockDenied(p,e,15,0,n,1) || !clockDenied(p,e,15,b+4,n,1) ||
        !clockDenied(p,e,15,0x7fffffffd000,n,1) || !clockDenied(p,e,15,UINT64_MAX-4095,n,1) ||
        !clockDenied(p,e,15,b,n-1,1) || !clockDenied(p,e,15,b,n+1,1) ||
        !clockDenied(p,e,15,b,n+(1ULL<<32),1) || !clockDenied(p,0,15,b,n,1) ||
        !clockDenied(p,97,15,b,n,1) || !clockMalformed(s,2,0) || !clockMalformed(s,2,6) ||
        !clockMalformed(s,3,0) || !clockMalformed(s,3,10) || !clockMalformed(s,3,UINT64_MAX))
        return __LINE__;
    for (size_t i=0; i<sizeof iwpTrace/sizeof iwpTrace[0]; ++i) {
        uint32_t reg = iwpTrace[i].csr, sample = iwpTrace[i].sample;
        uint32_t word = iwpTrace[i].output, budget = iwpTrace[i].budget;
        if (s[0] != reg || s[1] || s[2] != 1 || s[3] != i+1 || s[4] != budget || s[5] != e ||
            !clockDenied(p,e+1,15,b,n,1) || !clockDenied(p,e,15,b,n,2) ||
            !clockMalformed(s,0,reg^4) || !clockMalformed(s,0,reg^1) ||
            !clockMalformed(s,0,n) || !clockMalformed(s,0,reg+(1ULL<<32)) ||
            !clockMalformed(s,0,reg ? 0 : 0x24) || !clockMalformed(s,1,1) ||
            !clockMalformed(s,4,budget+1)) return __LINE__;
        if (budget) {
            /* Poll stages are never writable, even with zero credit and a
               plausible RMW. A miss requests an external 10 us completion. */
            uint32_t miss = reg ? 0x0c200441 : 0x201;
            if (!clockMalformed(s,4,0)) return __LINE__;
            s[4] = 0;
            s[1] = reg ? 0x0c200440 : 0x00400201;
            if (!clockMalformed(s,2,2)) return __LINE__;
            s[4] = budget;
            s[1] = 0;
            if (!clockTransfer(s,1,reg,miss,3) || s[4] != budget-1 ||
                !clockDenied(p,e,15,b,n,3) || !clockDenied(p,e,15,b,n,1) ||
                iwpStep(p,e,15,3,reg,10) != 1 || !clockTransfer(s,1,reg,sample,reg ? 4 : 1))
                return __LINE__;
            continue;
        }
        if (!clockTransfer(s,1,reg,sample,2) || s[1] != word || !clockDenied(p,e,15,b,n,1) ||
            !clockDenied(p,e-1,15,b,n,2) || !clockDenied(p,e,15+(1ULL<<32),b,n,2) ||
            !clockMalformed(s,0,n-4) || !clockMalformed(s,0,reg^4) || !clockMalformed(s,1,0) ||
            !clockMalformed(s,1,word+(1ULL<<32)) || !clockMalformed(s,1,sample) ||
            !clockMalformed(s,4,1)) return __LINE__;
        for (unsigned bit=1; bit<=16; bit*=2)
            if (!clockDenied(p,e,15^bit,b,n,2)) return __LINE__;
        if (!reg && !clockMalformed(s,1,word|0x02000000)) return __LINE__;
        if (reg == 0x24 && (!clockMalformed(s,1,word|0x80) ||
            !clockMalformed(s,1,word^0x08000000))) return __LINE__;
        if (reg == 0x3c && !clockMalformed(s,1,0xa5a5a5a2)) return __LINE__;
        if (!clockTransfer(s,2,reg,word,1)) return __LINE__;
    }
    if (s[2] != 4 || !clockDenied(p,e,15,b,n,4) || !clockDenied(p,e,15,b,n,1)) return __LINE__;
    /* Exact adjacency on the other side, and a real bad sample. Unlike a
       preflight denial, iwpStep consumes this read and stops the machine. */
    s = clockRig+0x5000/8;
    memset(s,0,48);
    if (iwpOpen((uintptr_t)s,e,15) != 1 || !clockTransfer(s,1,0,0xffffffff,0) || s[2] ||
        !clockDenied((uintptr_t)s,e,15,b,n,1)) return __LINE__;
    return 0;
}
