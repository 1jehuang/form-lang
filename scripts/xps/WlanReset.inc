#include "sc_reset.h"
#include "sc_fixture.h"

/* Fork one trusted guest snapshot. An active fault must latch a refusal:
 * no new record, no retry with good inputs, no second doorbell. */
static int scResetRefused(uint64_t *a, uint64_t rights, uint64_t now, uint64_t event,
                          const uint64_t *sample, const uint64_t *good) {
    uint64_t *s=a+0xda00/8, saved[8], p=(uintptr_t)a, epoch=s[1];
    memcpy(saved,s,sizeof saved);
    if (scResetStep(p,epoch,rights,now,event,(uintptr_t)sample) || s[0] ||
        s[1]!=epoch || s[2]!=saved[2] || memcmp(s+4,saved+4,4*sizeof *s)) return 0;
    a[0xd000/8]=0; /* also restore a lost halt precondition */
    if (scResetStep(p,epoch,31,saved[3],saved[0],(uintptr_t)good) || s[0] ||
        scResetOpen(p,epoch,31,saved[3])) return 0;
    memcpy(s,saved,sizeof saved);
    return 1;
}

static int testWlanReset(void) {
    uint64_t *a=scFixture(1);
    uint64_t *boot=a+0xd000/8, *s=a+0xda00/8, p=(uintptr_t)a;
    uint64_t epoch=UINT64_C(0x100000017), saved[8];
    const uint64_t empty[8]={0}, latest=UINT64_MAX-200000;
    s[-1]=0x12345678;
    s[8]=0x87654321;
    boot[1]=epoch;
    if (scResetOpen(0,epoch,31,1) || scResetStep(0,epoch,31,1,0,0) ||
        scResetOpen(p,epoch,31,1)) return __LINE__;
    boot[7]=0x200030003;
    if (scResetOpen(p,epoch,31,1)) return __LINE__;
    boot[18]=116;
    if (scResetOpen(p,epoch,31,1)) return __LINE__;
    boot[18]=1;
    boot[7]=0x100030002;
    if (scResetOpen(p,epoch,31,1)) return __LINE__;
    boot[7]=0x200030003;
    boot[0]=13;
    if (scResetOpen(p,epoch,31,1)) return __LINE__;
    boot[0]=0;
    if (scResetOpen(p,0,31,1) || scResetOpen(p,epoch-1,31,1) ||
        scResetOpen(p,epoch,31,latest+1) || scResetOpen(p,epoch,31,UINT64_MAX) ||
        scResetStep(p,epoch,31,1,1,0)) return __LINE__;
    for (unsigned bit=1;bit<=32;bit*=2)
        if (scResetOpen(p,epoch,31^bit,1)) return __LINE__;
    if (memcmp(s,empty,sizeof empty)) return __LINE__;
    uint64_t action=scResetOpen(p,epoch,31,70000);
    const uint64_t irq[]={15,0,4};
    if (action!=1 || !scResetRefused(a,31,270001,1,irq,irq)) return __LINE__;
    /* The controller ends at s[7]. The execution adapter owns s[8..11]. */
    if (s[8]!=0x87654321) return __LINE__;
    s[8]=0;
    s[12]=0x87654321;
    int r=scResetReplay((uint8_t *)a,epoch,action);
    if (r) return r;
    if (s[8]!=6 || s[12]!=0x87654321) return __LINE__;
    s[8]=0x87654321;
    memcpy(saved,s,sizeof saved);
    if (scResetStep(p,epoch,31,70131,1,(uintptr_t)irq) || scResetOpen(p,epoch,31,70131) ||
        memcmp(s,saved,sizeof saved)) return __LINE__;

    /* Independent epoch at the upper clock bound. Successful samples may
     * share a timestamp. Ignore unrelated IPC bits, but never TOP reset. */
    memset(s,0,sizeof saved);
    boot[1]=++epoch;
    boot[18]=115;
    const uint64_t replies[][3]={{15,0,4},{0x110,0x80000019,0},{0x2810,0x8000,0}};
    const uint64_t times[]={latest,latest+100000,UINT64_MAX-1,UINT64_MAX-1};
    action=scResetOpen(p,epoch,31,latest);
    for (unsigned i=0;i<3;++i) {
        uint64_t event=i+1, now=times[i];
        const uint64_t *good=replies[i];
        if (action!=event || s[0]!=event || s[1]!=epoch || s[2]!=UINT64_MAX || s[3]!=now)
            return __LINE__;
        memcpy(saved,s,sizeof saved);
        if (scResetOpen(p,epoch,31,now) || scResetStep(p,0,31,now,event,(uintptr_t)good) ||
            scResetStep(p,epoch-1,31,now,event,(uintptr_t)good)) return __LINE__;
        boot[1]=epoch+1;
        if (scResetStep(p,epoch,31,now,event,(uintptr_t)good) ||
            scResetStep(p,epoch+1,31,now,event,(uintptr_t)good) || memcmp(saved,s,sizeof saved))
            return __LINE__;
        boot[1]=epoch;
        boot[0]=13;
        if (!scResetRefused(a,31,now,event,good,good)) return __LINE__;
        for (unsigned bit=1;bit<=32;bit*=2)
            if (!scResetRefused(a,31^bit,now,event,good,good)) return __LINE__;
        for (unsigned other=0;other<=4;++other)
            if (other!=event && !scResetRefused(a,31,now,other,good,good)) return __LINE__;
        if (!scResetRefused(a,31,now,event,0,good) ||
            !scResetRefused(a,31,now-1,event,good,good) ||
            !scResetRefused(a,31,UINT64_MAX,event,good,good)) return __LINE__;
        uint64_t bad[3];
        for (unsigned word=0;word<3;++word) {
            if (event==2 && word==1) continue;
            for (unsigned bit=0;bit<64;++bit) {
                memcpy(bad,good,sizeof bad);
                bad[word]^=UINT64_C(1)<<bit;
                if (!scResetRefused(a,31,now,event,bad,good)) return __LINE__;
            }
        }
        if (event==2) {
            const uint64_t invalid[]={0,0x20,0x30,0x50,0xffffffff,0xa5a5a5af,0x5a5a5a5f,0x100000010};
            memcpy(bad,good,sizeof bad);
            for (size_t j=0;j<sizeof invalid/sizeof invalid[0];++j) {
                bad[1]=invalid[j];
                if (!scResetRefused(a,31,now,event,bad,good)) return __LINE__;
            }
        }
        action=scResetStep(p,epoch,31,times[i+1],event,(uintptr_t)good);
    }
    if (action!=4 || s[0]!=4 || s[1]!=epoch || s[2]!=UINT64_MAX || s[3]!=UINT64_MAX-1 ||
        boot[0] || boot[1]!=epoch || boot[7]!=0x200030003 || boot[18]!=115 ||
        s[-1]!=0x12345678 || s[8]!=0x87654321) return __LINE__;
    return 0;
}
