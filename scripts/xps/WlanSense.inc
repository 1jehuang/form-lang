#include "sc_fixture.h"

extern uint64_t scSenseLine(uint64_t) __asm__("fk_1_scSenseLine");

/* Fork one active private control page to exercise a bad input. Even
 * after restoring a good GP, a halted epoch must not issue another list. */
static int scSenseFault(uint64_t *a, unsigned step, unsigned grant, unsigned vector,
                        uint32_t gp, int sampled) {
    uint64_t *page=a+0xd000/8, saved[512], p=(uintptr_t)a, bar=(uintptr_t)scBar;
    const uint64_t epoch=page[1], raw[]={vector,scBar[0x2800/4],scBar[0x2808/4]};
    memcpy(saved,page,sizeof saved);
    scSample(0x24,gp);
    if (scService(p,epoch,step,grant,bar,vector) || page[0] || page[0xf00/8]!=15 ||
        scCompareBar() || memcmp(a+0xdd00/8,sampled ? raw : saved+0xd00/8,sizeof raw)) return 0;
    scSample(0x24,0x08300040);
    if (scService(p,epoch,step,step<9 ? 0x21f1f : 0x31f1f,bar,scSenseLine(step)) ||
        scCompareBar()) return 0;
    memcpy(page,saved,sizeof saved);
    return 1;
}

static int testWlanSense(void) {
    uint64_t *a=scFixture(0), *s=a+0xd000/8, saved[512];
    const uint64_t p=(uintptr_t)a, bar=(uintptr_t)scBar, epoch=UINT64_C(0x100000071);
    const unsigned vector[]={16,16,16,15,16,16,0,0,0,16,0,0,16,0};
    const unsigned phase[]={1,1,2,3,3,4,4,5,6,7,9,10,11,12};
    const uint32_t gp=0x08300040;
    if (scSenseLine(14)!=17 || scSenseLine(UINT64_MAX)!=17) return __LINE__;
    s[1]=epoch;
    s[2]=0x2000000;
    s[6]=4096;
    s[16]=0x1000000;
    memset(a+0xdd00/8,0x77,24);
    s[0xd78/8]=UINT64_C(0x0011310000000480);
    scSample(0x28,0x480);
    scSample(0x9c,0x113100);
    scSample(0x24,gp);
    for (unsigned i=0;i<14;++i) {
        unsigned grant=i<9 ? 0x21f1f : 0x31f1f;
        if (scSenseLine(i)!=vector[i]) return __LINE__;
        s[0]=phase[i];
        s[17]=i<12 ? i : 12;
        s[32]=phase[i];
        s[33]=i ? epoch : 0;
        s[0xf00/8]=i;
        s[0xf08/8]=bar;
        memcpy(saved,s,sizeof saved);
        if (scService(p,epoch+1,i,grant,bar,vector[i]) ||
            scService(p,epoch,i,grant,p+0x2ff000,vector[i]) ||
            scService(p,epoch,i,grant,bar+1,vector[i]) ||
            scService(p,epoch,i+1,grant,bar,vector[i]) ||
            memcmp(saved,s,sizeof saved) || scCompareBar()) return __LINE__;
        if (!scSenseFault(a,i,grant^0x20000,vector[i],gp,0) ||
            !scSenseFault(a,i,grant^0x10000,vector[i],gp,0) ||
            !scSenseFault(a,i,grant,vector[i]^1,gp,0)) return __LINE__;
        if (i<3) {
            if (!scSenseFault(a,i,grant,vector[i],gp|128,0)) return __LINE__;
            /* Even an ignored high bit changing after wake is a new identity.
             * A mismatch must not dispatch or issue, even on step zero. */
            for (unsigned j=0;j<2;++j) {
                const unsigned off=j ? 0x9c : 0x28;
                const uint32_t good=j ? 0x113100 : 0x480;
                for (uint32_t bit=1;bit;bit<<=1) {
                    scSample(off,good^bit);
                    if (scService(p,epoch,i,grant,bar,16) || scCompareBar()) return __LINE__;
                    scSample(off,good);
                    if (scService(p,epoch,i,grant,bar,16) || scCompareBar() || s[0] ||
                        s[0xf00/8]!=15) return __LINE__;
                    s[0]=saved[0];
                    s[0xf00/8]=i;
                    if (memcmp(saved,s,sizeof saved)) return __LINE__;
                }
            }
        }
        const unsigned guards[]={16,17,0xf08/8,33};
        for (size_t j=0;j<(i ? 4u : 3u);++j) {
            unsigned n=guards[j];
            uint64_t word=s[n];
            s[n]=j ? word^1 : 0;
            if (!scSenseFault(a,i,grant,vector[i],gp,0)) return __LINE__;
            s[n]=word;
        }
        if (i!=3 && i!=6) continue;
        scSample(0x2800,0);
        scSample(0x2808,i==3);
        for (uint32_t bit=1;bit;bit<<=1) {
            if ((bit & 0xbb300040) && !scSenseFault(a,i,grant,vector[i],gp^bit,0))
                return __LINE__;
            scSample(0x2800,bit);
            if (!scSenseFault(a,i,grant,vector[i],gp|128,1)) return __LINE__;
            scSample(0x2800,0);
            scSample(0x2808,bit^(i==3));
            if (!scSenseFault(a,i,grant,vector[i],gp,1)) return __LINE__;
            scSample(0x2808,i==3);
        }
    }
    /* A valid context list advances the dispatch counter, but an absent
     * ownership bit must still stop the service without a BAR write. */
    s[0]=s[17]=s[0xf00/8]=1;
    scSample(0,0);
    if (scService(p,epoch,1,0x21f1f,bar,16) || s[0] || s[17]!=2 || s[8]!=0x200000118 ||
        s[0xf00/8]!=15 || scCompareBar()) return __LINE__;
    return 0;
}
