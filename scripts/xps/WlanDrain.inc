#include "sc_drain.h"
#include "sc_fixture.h"

/* Fork a private pending record in this test only. An active refusal
 * must invalidate it even after restoring the correct inputs. */
static int scDrainFault(uint64_t *a, uint64_t rights, uint64_t event,
                        uint64_t addr, uint64_t value) {
    uint64_t *s=a+0xdc00/8, before[6], p=(uintptr_t)a, epoch=s[5];
    uint64_t grant=s[2]==2 ? 7 : s[2]==5 ? s[1] : 127;
    uint64_t good=s[2]==1 ? 0x00300040 : s[2]==7 ? 0x80000000 : s[1];
    memcpy(before,s,sizeof before);
    if (scDrainStep(p,epoch,rights,event,addr,value) || s[2]) return 0;
    a[0xd000/8]=0;
    if (scDrainStep(p,epoch,grant,before[2],before[0],good) || s[2] ||
        scDrainOpen(p,epoch,7,16,0xffd4fffe,0x93fffe10)) return 0;
    memcpy(s,before,sizeof before);
    return 1;
}

/* Fork from the first status request. SRAM and descriptor fetch can
 * both be idle for every sample without an RXF idle observation. */
static int scDrainTimeout(uint64_t *a) {
    uint64_t *s=a+0xdc00/8, p=(uintptr_t)a, epoch=s[5], last[6];
    for (unsigned n=100;n;--n) {
        uint64_t read[]={0xa07824,0,7,9,n,epoch}, delay[]={0xa07824,10,3,9,n-1,epoch};
        if (memcmp(s,read,sizeof read)) return __LINE__;
        if (n==1) memcpy(last,s,sizeof last);
        if (scDrainStep(p,epoch,127,7,0xa07824,0x60000000|n)!=3 ||
            memcmp(s,delay,sizeof delay)) return __LINE__;
        if (!scDrainFault(a,127,3,0xa07824,9) || !scDrainFault(a,127,3,0x24,10) ||
            !scDrainFault(a,127,7,0xa07824,0x80000000) ||
            !scDrainFault(a,63,3,0xa07824,10)) return __LINE__;
        if (scDrainStep(p,epoch,127,3,0xa07824,10)!=(n>1) || s[2]!=(n>1)) return __LINE__;
        if (n>1) {
            uint64_t gp[]={0x24,0,1,9,n-1,epoch};
            if (memcmp(s,gp,sizeof gp) ||
                scDrainStep(p,epoch,127,1,0x24,0x00300040)!=7) return __LINE__;
        }
    }
    if (scDrainStep(p,epoch,127,7,0xa07824,0x80000000) ||
        scDrainOpen(p,epoch,7,16,0xffd4fffe,0x93fffe10)) return __LINE__;
    /* The hundredth sample is still eligible, never a hundred-and-first. */
    memcpy(s,last,sizeof last);
    uint64_t done[]={0xa07824,0,4,9,0,epoch};
    if (scDrainStep(p,epoch,127,7,0xa07824,0x80000000)!=4 ||
        memcmp(s,done,sizeof done)) return __LINE__;
    return 0;
}

static int testWlanDrain(void) {
    uint64_t *a=scFixture(2);
    uint64_t *boot=a+0xd000/8, *s=a+0xdc00/8, p=(uintptr_t)a;
    uint64_t epoch=UINT64_C(0x100000057), saved[6], zero[6]={0};
    /* Independent Q0 and BZ cause sets, not ALIVE-only or pre-BZ. */
    const uint32_t fh=1u|(1u<<16)|(1u<<17)|(1u<<19)|(1u<<21);
    const uint32_t hw=15u|(1u<<5)|(1u<<6)|(1u<<7)|(1u<<8)|(1u<<26)|
                      (1u<<27)|(1u<<29)|(1u<<30);
    s[-1]=0x12345678;
    s[6]=0x87654321;
    if (scDrainOpen(0,epoch,7,16,~fh,~hw) || scDrainStep(0,epoch,7,2,0x2804,fh) ||
        scDrainOpen(p,0,7,16,~fh,~hw) || scDrainOpen(p,epoch,7,16,~fh,~hw)) return __LINE__;
    boot[1]=epoch;
    boot[0]=12;
    if (scDrainOpen(p,epoch,7,16,~fh,~hw)) return __LINE__;
    boot[0]=0;
    if (scDrainOpen(p,epoch-1,7,16,~fh,~hw) || scDrainOpen(p,epoch,7,15,~fh,~hw) ||
        scDrainOpen(p,epoch,7,17,~fh,~hw) || scDrainOpen(p,epoch,7,16,~fh,0xfffffffe) ||
        scDrainStep(p,epoch,7,2,0x2804,fh)) return __LINE__;
    for (unsigned bit=1;bit<=128;bit*=2)
        if (scDrainOpen(p,epoch,7^bit,16,~fh,~hw)) return __LINE__;
    for (uint64_t bit=1;bit<=UINT64_C(0x100000000);bit*=2)
        if (scDrainOpen(p,epoch,7,16,~fh^bit,~hw) ||
            scDrainOpen(p,epoch,7,16,~fh,~hw^bit)) return __LINE__;
    if (memcmp(s,zero,sizeof zero)) return __LINE__;
    a[0xda08/8]=epoch;
    a[0xda00/8]=4;
    a[0xda40/8]=6;
    int r=scDrainReplay((uint8_t *)a,epoch,scDrainOpen(p,epoch,7,16,~fh,~hw));
    if (r) return r;
    if (scDrainOpen(p,epoch,7,16,~fh,~hw) || scDrainStep(p,epoch,127,4,0xa07824,0) ||
        s[2] || scDrainStep(p,epoch,127,7,0xa07824,0x80000000)) return __LINE__;

    /* A separate halted epoch. RF kill active, first sample idle. */
    memset(s,0,sizeof zero);
    boot[1]=++epoch;
    const struct { unsigned action, rights, addr, value; } trace[]={
        {2,7,0x2804,fh}, {2,7,0x280c,hw}, {5,15,0,15}, {5,31,0,31},
        {5,63,0,63}, {5,127,0,127}, {1,127,0x24,0x00300040},
        {6,127,0xa07880,0}, {1,127,0x24,0x04300040}, {7,127,0xa07824,0xe0000000}
    };
    uint64_t action=scDrainOpen(p,epoch,7,16,~fh,~hw);
    for (size_t i=0;i<sizeof trace/sizeof trace[0];++i) {
        uint64_t grant=trace[i].rights, addr=trace[i].addr, v=trace[i].value;
        uint64_t next[]={addr,(action==1 || action==7) ? 0 : v,trace[i].action,
                         i<8 ? i+1 : 9,i<8 ? 0 : 100,epoch};
        if (action!=trace[i].action || memcmp(s,next,sizeof next)) return __LINE__;
        memcpy(saved,s,sizeof saved);
        if (scDrainOpen(p,epoch,7,16,~fh,~hw) || scDrainStep(p,0,grant,action,addr,v) ||
            scDrainStep(p,(uint32_t)epoch,grant,action,addr,v)) return __LINE__;
        boot[1]=epoch+1;
        if (scDrainStep(p,epoch,grant,action,addr,v) || scDrainStep(p,epoch+1,grant,action,addr,v) ||
            memcmp(s,saved,sizeof saved)) return __LINE__;
        boot[1]=epoch;
        boot[0]=1;
        if (!scDrainFault(a,grant,action,addr,v) || !scDrainFault(a,grant,0,addr,v) ||
            !scDrainFault(a,grant,action,addr+4,v) ||
            !scDrainFault(a,grant,action==1 ? 7 : 1,addr,v)) return __LINE__;
        for (unsigned bit=1;bit<=128;bit*=2)
            if (!scDrainFault(a,grant^bit,action,addr,v)) return __LINE__;
        if (action==5 && grant!=127 && !scDrainFault(a,127,5,0,127)) return __LINE__;
        if (action==1 || action==7) {
            if (!scDrainFault(a,grant,action,addr,0xffffffff) ||
                !scDrainFault(a,grant,action,addr,v+UINT64_C(0x100000000))) return __LINE__;
            for (unsigned n=0;n<16;++n)
                if (!scDrainFault(a,grant,action,addr,0xa5a5a5a0+n) ||
                    !scDrainFault(a,grant,action,addr,0x5a5a5a50+n)) return __LINE__;
            if (action==1) {
                const unsigned bits[]={6,7,20,21,28,29,31};
                for (size_t j=0;j<sizeof bits/sizeof bits[0];++j)
                    if (!scDrainFault(a,grant,1,addr,v^(1u<<bits[j]))) return __LINE__;
            } else {
                r=scDrainTimeout(a);
                if (r) return r;
                memcpy(s,saved,sizeof saved);
            }
        } else if (!scDrainFault(a,grant,action,addr,v^1)) return __LINE__;
        action=scDrainStep(p,epoch,grant,action,addr,v);
    }
    uint64_t done[]={0xa07824,0,4,9,0,epoch};
    if (action!=4 || memcmp(s,done,sizeof done) || boot[0] || boot[1]!=epoch ||
        s[-1]!=0x12345678 || s[6]!=0x87654321) return __LINE__;
    return 0;
}
