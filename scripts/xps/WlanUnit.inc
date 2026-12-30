/* Disposable guest only. Synthetic register bytes, never a live mapping.
 * Include after WlanDma.inc and WlanDomain.inc (sdPayload, domainSeed).
 * Every failure probe branches from its own saved synthetic world. */
extern uint64_t scUnit(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scUnit");

static _Alignas(4096) struct suMemory {
    uint8_t left[4096], m[4096], gap[4096], q[8192], right[4096];
} suIo, suExpected;
static _Alignas(4096) uint8_t suBar[0x4000];
static _Alignas(4096) uint64_t suPages[0x9000/8];
static uint64_t suState[20], suCert[24], suGrant[20];
static uint8_t suDmar[72];

enum { SU_EPOCH=13, SU_ROOT=0x200000, SU_ARENA=0x400000, SU_IQ=0x209000 };

static void su32(uint8_t *p, uint32_t x) { memcpy(p,&x,4); }
static void su64(uint8_t *p, uint64_t x) { memcpy(p,&x,8); }

static void suChecksum(void) {
    unsigned sum=0;
    suDmar[9]=0;
    for (unsigned i=0;i<sizeof suDmar;++i) sum+=suDmar[i];
    suDmar[9]=(uint8_t)(0-sum);
}

static void suWitness(void) {
    uint64_t phase=suState[16];
    suCert[16]=phase;
    suCert[17]=suState[17];
    suCert[18]=suState[18]+1;
    suCert[19]=phase==0 ? 0xff : phase<8 ? 0x1ff : 0x3ff;
}

static int suSetup(void) {
    uint64_t a=(uintptr_t)sdPayload, bar=(uintptr_t)suBar, out=(uintptr_t)suPages;
    uint64_t grant=(uintptr_t)suGrant, rt=SU_ROOT|0x400;
    domainSeed(a,SU_EPOCH,bar,suGrant,out,SU_ROOT,SU_ARENA,0x2000000);
    if (scDomain(a,SU_EPOCH,bar,grant,out,0x9000)!=rt) return __LINE__;
    memset(suBar,0xb9,sizeof suBar);
    memset(&suIo,0xe7,sizeof suIo);
    memset(suIo.m,0,sizeof suIo.m);
    su32(suIo.m,0x71);
    su64(suIo.m+8,UINT64_C(0xe9de008cee690402));
    su64(suIo.m+16,UINT64_C(0x12c89804f0efda));
    su32(suIo.m+0x38,0x80000000);
    su32(suIo.m+0xa0,0x80000000);
    /* One explicit single-hop DRHD, no aliases, RMRRs or bypass. */
    memset(suDmar,0,sizeof suDmar);
    su32(suDmar,0x52414d44);
    su32(suDmar+4,sizeof suDmar);
    suDmar[8]=1;
    suDmar[36]=41;
    suDmar[50]=24;
    su64(suDmar+56,0xfed90000);
    suDmar[64]=1;
    suDmar[65]=8;
    suDmar[70]=20;
    suDmar[71]=3;
    suChecksum();
    memset(suState,0,sizeof suState);
    const uint64_t ticket[]={
        SU_EPOCH,a,bar,grant,out,rt,(uintptr_t)suIo.q,SU_IQ,8192,
        (uintptr_t)suIo.m,0xfed90000,4096,(uintptr_t)suDmar,sizeof suDmar,
        10000,0xdab50a17,0,0,1,0xff,0x402,0xa3,(uintptr_t)suState,0x9000
    };
    memcpy(suCert,ticket,sizeof ticket);
    return 0;
}

/* Compare the entire register page, ring, status page, adjacent guards,
 * loan, ticket and private state after each transition, including polls. */
static int suTry(uint64_t expect) {
    uint64_t u[20], c[24], g[20];
    memcpy(u,suState,sizeof u);
    memcpy(c,suCert,sizeof c);
    memcpy(g,suGrant,sizeof g);
    memcpy(&suExpected,&suIo,sizeof suIo);
    uint64_t phase=u[16], serial=u[17];
    if (expect) {
        uint8_t *m=suExpected.m, *q=suExpected.q;
        if (phase!=expect) switch (phase) {
        case 0:
            memcpy(u,c,128);
            memset(q,0,4*32);
            su64(q,1|(1<<4));                      /* global context */
            su64(q+32,7|(3<<4));                  /* global PASID */
            su64(q+64,2|(1<<4)|(3<<6));           /* global IOTLB + drains */
            su64(q+96,5|(1<<5)|(1<<6)|(c[15]<<32));
            su64(q+104,c[7]+4096);
            su32(q+4096,0);
            break;
        case 1: su64(m+0x88,0); break;
        case 2: su64(m+0x90,c[7]|(1<<11)); break;
        case 3: su32(m+0x18,1<<26); break;
        case 4: su64(m+0x20,c[5]); break;
        case 5: su32(m+0x18,(1<<26)|(1<<30)); break;
        case 6: su64(m+0x88,4*32); break;
        case 7: break;
        case 8: su32(m+0x18,(1<<26)|(1u<<31)); break;
        case 9: break;
        default: return __LINE__;
        }
        u[16]=expect;
        u[17]=serial+1;
        u[18]=c[18];
        u[19]=m[0x80];
    } else if (phase>0 && phase<10) u[16]=11;
    uint64_t result=scUnit((uintptr_t)suState,(uintptr_t)suCert,(uintptr_t)suIo.m,
                           SU_EPOCH,serial,c[18]);
    if (result!=expect || memcmp(&suIo,&suExpected,sizeof suIo) ||
        memcmp(u,suState,sizeof u) || memcmp(c,suCert,sizeof c) ||
        memcmp(g,suGrant,sizeof g)) return __LINE__;
    return 0;
}

/* A current active failure must poison permanently. Restore only the
 * disposable fixture, never a real epoch or a partially installed unit. */
static int suDenied(void) {
    uint64_t phase=suState[16];
    if (suTry(0)) return __LINE__;
    if (phase && (suState[16]!=11 || suTry(0))) return __LINE__;
    suState[16]=phase;
    return 0;
}

static int suFlip(uint8_t *p, uint8_t mask) {
    *p^=mask;
    int error=suDenied();
    *p^=mask;
    return error;
}

static int suCold(void) {
    uint64_t c=(uintptr_t)suCert, u=(uintptr_t)suState, m=(uintptr_t)suIo.m;
    if (scUnit(0,c,m,SU_EPOCH,0,1) || scUnit(u,c+1,m,SU_EPOCH,0,1) ||
        scUnit(u,c,m+1,SU_EPOCH,0,1) || scUnit(u,u,m,SU_EPOCH,0,1) ||
        scUnit(m,c,m,SU_EPOCH,0,1) || scUnit(u,m,m,SU_EPOCH,0,1) ||
        scUnit(u,c,m,0,0,1) || scUnit(u,c,m,SU_EPOCH,1,1)) return __LINE__;
    const uint64_t deny[][2]={
        {0,14},{1,m},{2,m},{3,m},{4,m},{5,SU_ROOT},{6,m},{6,c&~UINT64_C(4095)},
        {6,(uintptr_t)suBar},{6,(uintptr_t)sdPayload+0x2ff000},
        {6,(uintptr_t)suPages+0x8000},{6,(uintptr_t)suIo.q+8},
        {7,0xff000},{7,0x7ffff000},{7,SU_IQ+1},{7,SU_ROOT-4096},
        {7,SU_ROOT+0x8000},{7,SU_ARENA-4096},{7,SU_ARENA+0x2ff000},
        {8,4096},{9,m+4096},{10,0xfed91000},{11,4095},{12,m},
        {12,UINT64_MAX-7},{13,63},{13,65537},{14,1},{15,0},{15,UINT64_C(1)<<32},
        {16,1},{17,1},{18,0},{19,0x1ff},{20,0x406},{21,0xa2},{22,u+8},{23,0x8000}
    };
    for (unsigned i=0;i<sizeof deny/sizeof *deny;++i) {
        uint64_t *word=&suCert[deny[i][0]], old=*word;
        *word=deny[i][1];
        if (suDenied()) return __LINE__;
        *word=old;
    }
    suDmar[71]=2;
    suChecksum();
    if (suDenied()) return __LINE__;
    suDmar[71]=3;
    suChecksum();
    /* Legacy ICC, IVT and dirty cold snapshot. */
    if (suFlip(suIo.m+0x2f,128) || suFlip(suIo.m+0xeff,128) ||
        suFlip(suIo.m+0x20,1) || suFlip(suIo.m+0x80,32) ||
        suFlip(suIo.m+0x88,32) || suFlip(suIo.m+0x90,1)) return __LINE__;
    for (unsigned i=0;i<8;++i)
        if (suFlip((uint8_t *)&suCert[19],(uint8_t)(1u<<i))) return __LINE__;
    return 0;
}

static int suChallenge(void) {
    uint8_t *m=suIo.m;
    uint64_t phase=suState[16];
    if (suFlip(m+0x34,16) || suFlip(m+0x410,1) || suFlip(m+0x1f,2) ||
        suFlip(m+0x3b,128) || suFlip(m+0xa3,64) || suFlip(m+0x9c,1)) return __LINE__;
    if (phase && (suFlip((uint8_t *)&suCert[19]+1,1) ||
                  suFlip((uint8_t *)&suCert[20],4))) return __LINE__;
    if (phase==3 && (suFlip(m+0x91,8) || suFlip(m+0x90,1) ||
                     suFlip(m+0x2f,128) || suFlip(m+0xeff,128))) return __LINE__;
    if (phase==5 && (suFlip(m+0x21,4) || suFlip(m+0x23,1))) return __LINE__;
    if (phase==6) {
        /* Every qword, including 128-bit padding and wait destination. */
        for (unsigned i=0;i<16;++i) if (suFlip(suIo.q+8*i,1)) return __LINE__;
        if (suFlip(suIo.q+4096,1) || suFlip(m+0x88,16) || suFlip(m+0x80,32)) return __LINE__;
    }
    if (phase==8) {
        const uint8_t faults[]={1,2,16,32,64};
        for (unsigned i=0;i<sizeof faults;++i) if (suFlip(m+0x34,faults[i])) return __LINE__;
        if (suFlip(m,1) || suFlip(m+8,1) || suFlip(m+16,1) || suFlip(m+0x3b,64) ||
            suFlip(m+0xa3,128) || suFlip(m+0x91,8) || suFlip(m+0x21,4) ||
            suFlip(m+0x88,32) || suFlip(m+0x80,32) || suFlip(suIo.q+4096,1) ||
            suFlip((uint8_t *)&suCert[19]+1,2) || suFlip((uint8_t *)&suCert[19],8) ||
            suFlip((uint8_t *)suPages+0x8fff,1) || suFlip((uint8_t *)&suGrant[19],1) ||
            suFlip(suDmar+9,1) || suFlip(sdPayload+0xdf00,1)) return __LINE__;
        for (unsigned i=0;i<16;++i) if (suFlip((uint8_t *)&suCert[i],1)) return __LINE__;
        uint64_t now=suCert[18];
        suCert[18]=suState[18];
        if (suDenied()) return __LINE__;
        suCert[18]=suCert[14];
        if (suDenied()) return __LINE__;
        suCert[18]=now;
    }
    return 0;
}

static int testWlanUnit(void) {
    if (suSetup() || suCold()) return __LINE__;
    uint8_t *m=suIo.m, *status=suIo.q+4096;
    for (unsigned phase=0;phase<10;++phase) {
        suWitness();
        if (suState[16]!=phase || suChallenge()) return __LINE__;
        if (phase==4 || phase==6 || phase==9) {
            /* Command pending: do not write GCMD again or advance. */
            su32(m+0x18,0xaaaaaaaa);
            if (suTry(phase)) return __LINE__;
            su32(m+0x1c,phase==4 ? 0x04000000 : phase==6 ? 0x44000000 : 0xc4000000);
            suWitness();
        }
        if (phase==7) {
            if (suFlip(m+0x80,16) || suFlip(m+0x80,160) || suFlip(m+0x88,16)) return __LINE__;
            su32(status,(uint32_t)suCert[15]);
            if (suDenied()) return __LINE__;  /* SW before full head */
            su32(status,0);
            for (unsigned head=0;head<=128;head+=32) {
                su64(m+0x80,head);
                if (suTry(7)) return __LINE__;  /* head==tail is insufficient */
                suWitness();
            }
            su64(m+0x80,96);
            if (suDenied()) return __LINE__;  /* regression */
            su64(m+0x80,128);
            su32(status,0x12345678);
            if (suDenied()) return __LINE__;
            su32(status,(uint32_t)suCert[15]);
        }
        if (suTry(phase+1)) return __LINE__;
        /* A stale serial or epoch has no effect and cannot poison a new owner. */
        uint64_t u=(uintptr_t)suState, c=(uintptr_t)suCert, serial=suState[17];
        if (scUnit(u,c,(uintptr_t)m,SU_EPOCH,serial-1,suState[18]) ||
            scUnit(u,c,(uintptr_t)m,SU_EPOCH+1,serial,suState[18]+1) ||
            suState[16]!=phase+1 || suState[17]!=serial ||
            memcmp(&suIo,&suExpected,sizeof suIo)) return __LINE__;
    }
    suWitness();
    if (suTry(0)) return __LINE__;  /* terminal is not reusable */
    for (unsigned i=0;i<sizeof suBar;++i) if (suBar[i]!=0xb9) return __LINE__;
    /* An independent pending-QIE world at the final available poll credit. */
    if (suSetup()) return __LINE__;
    for (unsigned i=1;i<=4;++i) {
        suWitness();
        if (suTry(i)) return __LINE__;
    }
    suState[17]=4095;
    suWitness();
    if (suTry(4)) return __LINE__;
    suWitness();
    if (suDenied()) return __LINE__;
    return 0;
}
