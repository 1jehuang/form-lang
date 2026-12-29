#include "sc_fixture.h"

extern uint64_t scWakeId(uint64_t) __asm__("fk_1_scWakeId");

/* Same private RAM as the other guest tests. Simulate the prepared state
 * only for these forks. The full probe derives it from scPrepare. */
static uint64_t *wakeFixture(uint64_t epoch) {
    uint64_t *a=scFixture(0);
    memset(a+0xd000/8,0,4096);
    a[0xd000/8]=8;
    a[0xd008/8]=epoch;
    scSample(0x28,0x480);
    scSample(0x9c,0x113100);
    return a;
}

/* Use the final possible ownership sample, then the last GP poll. Test
 * both timeout edges and an identity change at the last read. No sleeps. */
static int wakePoll(unsigned fault) {
    const uint64_t epoch=UINT64_C(0x100000081)+fault, bar=(uintptr_t)scBar;
    uint64_t *a=wakeFixture(epoch), *power=a+0xdd40/8, p=(uintptr_t)a;
    uint64_t serial=1, action=scWake(p,epoch,0,31,bar,0);
    for (size_t i=0;i<sizeof iwpTrace/sizeof *iwpTrace;++i) {
        const uint32_t csr=iwpTrace[i].csr, budget=iwpTrace[i].budget;
        const int timeout=(fault==1 && i==1) || (fault==2 && i==8);
        if (budget) {
            scSample(csr,csr ? 0x0c200441 : 0x201);
            for (unsigned left=budget;left;--left) {
                if (action!=1 || power[4]!=left || power[6]!=serial) return __LINE__;
                if (left==1 && !timeout) break;
                if (scWake(p,epoch,serial++,31,bar,1)!=3 || power[4]!=left-1) return __LINE__;
                action=scWake(p,epoch,serial++,31,bar,3);
            }
            if (timeout) {
                if (action || a[0xd000/8] || power[6]!=serial-1 || serial!=(i==1 ? 13 : 5024) ||
                    scWake(p,epoch,serial-1,31,bar,3) || scCompareBar()) return __LINE__;
                return 0;
            }
        }
        if (action!=1 || power[0]!=csr || power[3]!=i+1 || power[6]!=serial) return __LINE__;
        scSample(csr,iwpTrace[i].sample);
        if (i==8 && fault==3) scSample(0x28,0x1000480); /* same SC class */
        action=scWake(p,epoch,serial++,31,bar,1);
        if (iwpTrace[i].output) {
            if (action!=2 || power[1]!=iwpTrace[i].output) return __LINE__;
            scWant[csr/4]=iwpTrace[i].output;
            action=scWake(p,epoch,serial++,31,bar,2);
        }
        if (scCompareBar()) return __LINE__;
    }
    if (serial!=5023) return __LINE__;
    if (fault==3) {
        scSample(0x28,0x480);
        if (action || a[0xd000/8] || power[6]!=5022 || scWake(p,epoch,5022,31,bar,1))
            return __LINE__;
    } else if (action!=4 || power[6]!=0x2000 || a[0xd000/8]!=8 ||
               scWake(p,epoch,0x2000,31,bar,4) || scWake(p,epoch,serial,31,bar,1))
        return __LINE__;
    return scCompareBar() ? __LINE__ : 0;
}

static int testWlanWake(void) {
    const uint64_t epoch=UINT64_C(0x100000078), bar=(uintptr_t)scBar;
    uint64_t *a=wakeFixture(epoch), *s=a+0xd000/8, p=(uintptr_t)a, saved[512];
    const uint64_t id=UINT64_C(0x0011310000000480);
    const uint64_t mask=UINT64_C(0x10ffff000000ffff);
    memcpy(saved,s,sizeof saved);
    if (scWake(0,epoch,0,31,bar,0) || scWake(p+1,epoch,0,31,bar,0) ||
        scWake(p,epoch,0,31,p+0x2ff000,0) || scWake(p,epoch,0,31,0x7fffffffd000,0) ||
        scWake(p,epoch,0,31,bar+4,0) || scWake(p,epoch+1,0,31,bar,0) ||
        scWake(p,epoch,1,31,bar,0) || memcmp(saved,s,sizeof saved) || scCompareBar())
        return __LINE__;
    /* The classifier constrains exactly 33 bits. The lease stores all 64. */
    for (uint64_t bit=1;bit;bit<<=1) {
        const uint64_t pair=id^bit;
        scSample(0x28,pair);
        scSample(0x9c,pair>>32);
        if (scWakeId(bar)!=((bit & mask) ? 0 : pair)) return __LINE__;
        if (bit & mask) {
            if (scWake(p,epoch,0,31,bar,0) || s[0] || s[0xf08/8] || s[0xd70/8]) return __LINE__;
        } else if (scWake(p,epoch,0,31,bar,0)!=1 || s[0xd78/8]!=pair || s[0xf08/8]!=bar)
            return __LINE__;
        if (scCompareBar()) return __LINE__;
        memcpy(s,saved,sizeof saved);
    }
    scSample(0x28,0x480);
    const uint32_t bad[]={0,0x100,0x20000100,0x113000,0x113200,0x10113100,~0u,0xa5a5a5a5,0x5a5a5a5a};
    for (unsigned i=0;i<sizeof bad/sizeof *bad;++i) {
        scSample(0x9c,bad[i]);
        if (scWake(p,epoch,0,31,bar,0) || s[0] || scCompareBar()) return __LINE__;
        scSample(0x9c,0x113100);
        if (scWake(p,epoch,0,31,bar,0) || scCompareBar()) return __LINE__;
        memcpy(s,saved,sizeof saved);
    }
    /* Fork at an actual outstanding write. Even a plausible alternative
     * BAR inside the synthetic window must not receive that write. */
    scSample(0,0);
    if (scWake(p,epoch,0,31,bar,0)!=1 || scWake(p,epoch,1,31,bar,1)!=2) return __LINE__;
    memcpy(saved,s,sizeof saved);
    for (unsigned i=0;i<10;++i) {
        const uint64_t rights=i<6 ? 31^(1u<<i) : 31;
        const uint64_t target=i==6 ? bar+4096 : bar;
        const uint64_t action=i==7 ? 1 : i==8 ? 3 : i==9 ? 4 : 2;
        if (scWake(p,epoch,2,rights,target,action) || s[0] || scCompareBar() ||
            scWake(p,epoch,2,31,bar,2) || scCompareBar()) return __LINE__;
        memcpy(s,saved,sizeof saved);
    }
    for (unsigned fault=0;fault<=3;++fault) {
        int err=wakePoll(fault);
        if (err) return 1000*(fault+1)+err;
    }
    return 0;
}
