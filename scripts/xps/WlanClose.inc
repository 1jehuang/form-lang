#include "sc_close.h"
#include "sc_fixture.h"

/* Isolate the inter-stage checks. The probe vectors and snapshot test
 * additionally enter here from the full controller in one intact arena. */
static int testWlanClose(void) {
    const uint64_t epoch=UINT64_C(0x100000029);
    uint64_t *a=scFixture(0);
    uint64_t *s=a+0xd000/8, *cursor=a+0xde00/8, p=(uintptr_t)a;
    s[0]=13; s[1]=epoch; s[7]=0x200030003; s[18]=3;
    if (scClose(0,epoch,0,31,0,0) || scClose(p,0,0,31,0,0) || *cursor || s[0]!=13)
        return __LINE__;
    int err=scCloseReplay((uint8_t *)a,epoch);
    if (err) return 1000+err;
    /* Corrupt one terminal marker at a time. The active refusal latches
     * even if a well-formed completion turns up and the call is repeated. */
    static const struct { unsigned step, offset; } bad[]={
        {0,0x00}, {0,0x38}, {1,0xa08}, {1,0xa00}, {2,0xc28}, {2,0xc18},
        {2,0xc10}, {3,0x828}, {3,0x818}, {3,0x810}
    };
    uint64_t done[512];
    memcpy(done,s,sizeof done);
    for (size_t i=0;i<sizeof bad/sizeof bad[0];++i) {
        unsigned step=bad[i].step;
        uint64_t rights=step==0 ? 31 : step==1 ? 7 : 127;
        uint64_t x=step==1 ? 0xffd4fffe : 0, y=step==1 ? 0x93fffe10 : 0;
        memcpy(s,done,sizeof done);
        *cursor=step;
        if (!step) { s[0]=13; memset(s+0xa00/8,0,64); }
        if (step==1) memset(s+0xc00/8,0,48);
        if (step==2) memset(s+0x800/8,0,48);
        uint64_t *field=s+bad[i].offset/8;
        *field^=1;
        if (scClose(p,epoch,step,rights,x,y) || *cursor!=5) return __LINE__;
        *field^=1;
        if (scClose(p,epoch,step,rights,x,y) || scClose(p,epoch,5,rights,x,y) || *cursor!=5)
            return __LINE__;
    }
    return 0;
}
