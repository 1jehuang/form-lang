#include "sc_aperture.h"

/* Fork pristine post-dispatch records to corrupt individual guards. A
 * correct retry on a failed serial must not reach the aperture either. */
static int scPortFails(const uint64_t *state, unsigned step, unsigned rights) {
    uint8_t *s=scArena+0xd000;
    uint64_t p=(uintptr_t)scArena, epoch=state[1], b=(uintptr_t)scBar;
    const uint64_t stopped=0, fault=15;
    memcpy(s,state,4096);
    if (scPort(p,epoch,step,rights,b,0x4000) || scCompareBar() ||
        memcmp(s,&stopped,8) || memcmp(s+0xf00,&fault,8)) return 0;
    return !scPort(p,epoch,step,31,b,0x4000) && !scCompareBar();
}

static int testWlanPort(void) {
    const uint64_t epoch=UINT64_C(0x100000007), p=(uintptr_t)scArena, b=(uintptr_t)scBar;
    uint64_t s[512]={1,epoch,[16]=0x1000000,[17]=1,[0xf08/8]=b}, *d=s+32;
    memset(scWindow,0xc7,sizeof scWindow);
    memcpy(scOracle,scWindow,sizeof scWindow);
    if (scIrqOpen((uintptr_t)d,epoch,31,16)!=20) return __LINE__;
    memcpy(scArena+0xd000,s,4096);
    if (scPort(0,epoch,0,31,b,0x4000) || scPort(p,0,0,31,b,0x4000) ||
        scPort(p+1,epoch,0,31,b,0x4000) || scPort(p,epoch,0,31,b+4,0x4000) ||
        scPort(p,epoch,0,31,0,0x4000) || scPort(p,epoch,0,31,0x7fffffffd000,0x4000) ||
        scPort(p,epoch,0,31,p+0x2ff000,0x4000) || scPort(p,epoch,0,31,p+0xd000,0x4000) ||
        scPort(p,epoch,0,31,b,16383) || scPort(p,epoch,0,31,b,16385) ||
        memcmp(scArena+0xd000,s,4096) || scCompareBar()) return __LINE__;
    for (unsigned bit=1;bit<=32;bit*=2)
        if (!scPortFails(s,0,31^bit)) return __LINE__;
    for (unsigned j=4;j<44;++j) {
        d[j]^=1;
        if (!scPortFails(s,0,31)) return __LINE__;
        d[j]^=1;
    }
    uint64_t *cursor=s+0xf00/8;
    cursor[1]=0;
    if (!scPortFails(s,0,31)) return __LINE__;
    cursor[1]=b;
    for (unsigned i=0;i<14;++i) {
        /* No control phase zero can issue, even an otherwise valid list. */
        s[0]=0;
        s[17]=i<12 ? i+1 : 12;
        *cursor=i;
        if (!scPortFails(s,i,31)) return __LINE__;
    }
    s[0]=12; s[8]=0x100000460; s[9]=3; *cursor=12;
    const unsigned guards[]={0,8,9,16,17,33,0xf08/8};
    for (size_t i=0;i<sizeof guards/sizeof guards[0];++i) {
        uint64_t *v=s+guards[i], save=*v;
        *v=guards[i]==16 ? 0 : save^1;
        if (!scPortFails(s,12,31)) return __LINE__;
        *v=save;
    }
    /* Defect in the last PNVM operand must not partially unmask IRQs. */
    const uint64_t masks[]={0x100002804,0xffd4fffe,0x10000280c,0x93fffe10,0x100002810,1};
    memcpy(d+4,masks,sizeof masks);
    s[0]=5; s[8]=0x400a05c04; s[9]=0x100000; s[17]=7; *cursor=6;
    for (unsigned i=0;i<8;++i) {
        uint64_t *v=i<6 ? d+4+i : s+2+i;
        *v^=1;
        if (!scPortFails(s,6,31)) return __LINE__;
        *v^=1;
    }
    return 0;
}
