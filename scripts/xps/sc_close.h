#ifndef XPS_SC_CLOSE_H
#define XPS_SC_CLOSE_H

#include "sc_reset.h"
#include "sc_drain.h"
#include "sc_stop.h"

extern uint64_t scClose(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scClose");

/* Guest only. Step 0 supplies a synthetic usec clock. Step 1 must read
 * both masks back from the same window. IRQ, sync and ownership are
 * synthetic at every stage. No access to an actual mapping or device. */
static int scCloseReplay(uint8_t *a, uint64_t epoch) {
    static const struct {
        uint64_t rights, x, y, first;
    } steps[]={{31,1000000,0,1}, {7,0xffd4fffe,0x93fffe10,2}, {127,0,0,1}, {127,0,0,4}};
    uint64_t p=(uintptr_t)a;
    for (unsigned i=0;i<4;++i) {
        uint64_t rights=steps[i].rights, x=steps[i].x, y=steps[i].y, next=i+1;
        uint8_t saved[4096];
        memcpy(saved,a+0xd000,sizeof saved);
        if (scClose(p,epoch+1,i,rights,x,y) || scClose(p,epoch,i+1,rights,x,y) ||
            memcmp(a+0xd000,saved,sizeof saved)) return __LINE__;
        uint64_t action=i==1 ? scFlushOpen(p,epoch,rights,(uintptr_t)scBar,0x4000)
                             : scClose(p,epoch,i,rights,x,y);
        if (action!=steps[i].first || memcmp(a+0xde00,&next,sizeof next) ||
            a[0xd000] || scClose(p,epoch,i,rights,x,y) || scCompareBar()) return __LINE__;
        int err=0;
        if (!i) err=scResetReplay(a,epoch,action);
        if (i==1) err=scDrainReplay(a,epoch,action);
        if (i==2) err=scStopReplay(a,epoch,action);
        if (err) return (i+1)*100+err;
    }
    if (scClose(p,epoch,4,127,0,0) || scClose(p,epoch,0,31,1000010,0) ||
        a[0xde00]!=4) return __LINE__;
    return 0;
}

#endif
