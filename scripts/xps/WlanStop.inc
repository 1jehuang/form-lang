#include "sc_stop.h"

/* Fork a trusted guest record to inject one fault. No active failure may
 * issue a request, re-open or resume with the formerly correct completion. */
static int scStopRefused(uint64_t *a, uint64_t rights, uint64_t event,
                         uint64_t csr, uint64_t value, uint64_t good) {
    uint64_t *s=a+0xd800/8, saved[6], p=(uintptr_t)a, epoch=s[5];
    memcpy(saved,s,sizeof saved);
    if (scStopStep(p,epoch,rights,event,csr,value) || s[2]) return 0;
    a[0xd000/8]=0; /* restore admission after the live-phase fault */
    if (scStopStep(p,epoch,127,saved[2],0x24,good) || s[2] ||
        scStopOpen(p,epoch,127)) return 0;
    memcpy(s,saved,sizeof saved);
    return 1;
}

static int testWlanStop(void) {
    /* Only the private control page is used. Guest-only simulated phases. */
    static _Alignas(4096) uint64_t a[0xe000/8];
    uint64_t *boot=a+0xd000/8, *s=a+0xd800/8, p=(uintptr_t)a;
    uint64_t epoch=UINT64_C(0x100000017), saved[6], last[6];
    s[-1]=0x12345678;
    s[6]=0x87654321;
    if (scStopOpen(0,epoch,127) || scStopStep(0,epoch,127,1,0x24,0) ||
        scStopOpen(p,0,127) || scStopOpen(p,epoch,127)) return __LINE__;
    boot[1]=epoch;
    boot[0]=11;
    if (scStopOpen(p,epoch,127)) return __LINE__;
    boot[0]=0;
    for (unsigned bit=1;bit<=128;bit*=2)
        if (scStopOpen(p,epoch,127^bit)) return __LINE__;
    if (scStopOpen(p,epoch-1,127) || scStopStep(p,epoch,127,1,0x24,0x40)) return __LINE__;
    const uint64_t empty[6]={0};
    if (memcmp(s,empty,sizeof empty)) return __LINE__;
    int r=scStopReplay((uint8_t *)a,epoch,scStopOpen(p,epoch,127));
    if (r) return r;
    if (scStopOpen(p,epoch,127) || scStopStep(p,epoch,127,4,0x24,0) || s[2] ||
        scStopStep(p,epoch,127,2,0x24,0x0c000400)) return __LINE__;

    /* Another independent guest epoch, radio killed, no initial misses,
     * and MAC_INIT already cleared by the reset. Zero is a valid write. */
    memset(s,0,6*sizeof *s);
    boot[1]=++epoch;
    static const struct {
        unsigned action, stage, left, value;
    } trace[]={
        {1,1,0,0x04100040}, {2,1,0,0x24100040}, {1,2,10,0x34100040},
        {3,3,0,10000}, {1,4,0,0x30000040}, {2,4,0,0xb0000040},
        {3,5,0,10000}, {1,6,0,0}, {2,6,0,0}
    };
    uint64_t action=scStopOpen(p,epoch,127);
    for (size_t i=0;i<sizeof trace/sizeof trace[0];++i) {
        uint64_t v=trace[i].value, stage=trace[i].stage;
        if (action!=trace[i].action || s[0]!=0x24 || s[1]!=(action==1 ? 0 : v) ||
            s[2]!=action || s[3]!=stage || s[4]!=trace[i].left || s[5]!=epoch) return __LINE__;
        memcpy(saved,s,sizeof saved);
        if (scStopOpen(p,epoch,127) || scStopStep(p,0,127,action,0x24,v) ||
            scStopStep(p,epoch-1,127,action,0x24,v)) return __LINE__;
        boot[1]=epoch+1;
        if (scStopStep(p,epoch,127,action,0x24,v) ||
            scStopStep(p,epoch+1,127,action,0x24,v) || memcmp(saved,s,sizeof saved))
            return __LINE__;
        boot[1]=epoch;
        boot[0]=1;
        if (!scStopRefused(a,127,action,0x24,v,v)) return __LINE__;
        for (unsigned bit=1;bit<=128;bit*=2)
            if (!scStopRefused(a,127^bit,action,0x24,v,v)) return __LINE__;
        if (!scStopRefused(a,127,0,0x24,v,v) || !scStopRefused(a,127,action,0x20,v,v) ||
            !scStopRefused(a,127,action==1 ? 2 : 1,0x24,v,v)) return __LINE__;
        if (action==1) {
            if (!scStopRefused(a,127,1,0x24,0xffffffff,v) ||
                !scStopRefused(a,127,1,0x24,v+UINT64_C(0x100000000),v)) return __LINE__;
            for (unsigned n=0;n<16;++n)
                if (!scStopRefused(a,127,1,0x24,0xa5a5a5a0+n,v) ||
                    !scStopRefused(a,127,1,0x24,0x5a5a5a50+n,v)) return __LINE__;
            const unsigned bits[]={6,7,28,29,31};
            for (size_t j=0;j<sizeof bits/sizeof bits[0];++j) {
                if ((stage==2 && bits[j]==28) || (stage==6 && bits[j]==6)) continue;
                if (!scStopRefused(a,127,1,0x24,v^(1u<<bits[j]),v)) return __LINE__;
            }
        } else if (!scStopRefused(a,127,action,0x24,v^1,v)) return __LINE__;
        if (stage==2) {
            /* REQ plus the legacy CSR_RESET master-disabled bit is not
             * GP_CNTRL.DISABLE_STATUS. No eleventh poll after ten misses. */
            for (unsigned left=10;left;--left) {
                if (left==1) memcpy(last,s,sizeof last);
                if (scStopStep(p,epoch,127,1,0x24,0x24100140)!=3 || s[0]!=0x24 ||
                    s[1]!=10 || s[2]!=3 || s[3]!=2 || s[4]!=left-1 || s[5]!=epoch)
                    return __LINE__;
                if (!scStopRefused(a,127,3,0x24,10000,10) ||
                    !scStopRefused(a,127,1,0x24,v,10)) return __LINE__;
                if (scStopStep(p,epoch,127,3,0x24,10)!=(left>1) || s[2]!=(left>1))
                    return __LINE__;
            }
            if (scStopStep(p,epoch,127,1,0x24,v) || scStopOpen(p,epoch,127)) return __LINE__;
            memcpy(s,last,sizeof last);
            if (scStopStep(p,epoch,127,1,0x24,v)!=3 || s[1]!=10000 || s[3]!=3 || s[4])
                return __LINE__;
            memcpy(s,saved,sizeof saved);
        }
        action=scStopStep(p,epoch,127,action,0x24,v);
    }
    if (action!=4 || s[2]!=4 || s[3]!=6 || boot[0] || boot[1]!=epoch ||
        s[-1]!=0x12345678 || s[6]!=0x87654321) return __LINE__;
    return 0;
}
