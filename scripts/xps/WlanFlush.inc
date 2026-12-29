#include "sc_drain.h"
#include "sc_fixture.h"

/* No device. Fork a synthetic completed reset for validation of the
 * two mask readbacks, then the request and decreasing-credit guards. */
static int testWlanFlush(void) {
    uint64_t *a=scFixture(1), *d=a+0xdc00/8, *page=a+0xd000/8;
    const uint64_t p=(uintptr_t)a, b=(uintptr_t)scBar, epoch=UINT64_C(0x100000063);
    uint64_t saved[512];
    page[1]=a[0xda08/8]=epoch;
    a[0xda00/8]=4;
    a[0xda40/8]=6;
    memcpy(saved,page,sizeof saved);
    if (scFlushOpen(p,epoch,3,b,0x4000) || scFlushOpen(p,epoch+1,7,b,0x4000) ||
        scFlushOpen(p,epoch,7,b,0x3fff) || scFlushOpen(p,epoch,7,b+4096,0x4000) ||
        memcmp(saved,page,sizeof saved) || scCompareBar()) return __LINE__;
    const unsigned markers[]={0xda00,0xda08,0xda40};
    for (size_t i=0;i<sizeof markers/sizeof *markers;++i) {
        a[markers[i]/8]^=1;
        if (scFlushOpen(p,epoch,7,b,0x4000)) return __LINE__;
        a[markers[i]/8]^=1;
        if (memcmp(saved,page,sizeof saved) || scCompareBar()) return __LINE__;
    }
    for (unsigned i=0;i<2;++i) {
        unsigned off=i ? 0x280c : 0x2804;
        uint32_t mask=scWant[off/4];
        for (uint32_t bit=1;bit;bit<<=1) {
            scSample(off,mask^bit);
            if (scFlushOpen(p,epoch,7,b,0x4000) || a[0xde00/8]!=5 || d[5] || scCompareBar())
                return __LINE__;
            scSample(off,mask);
            if (scFlushOpen(p,epoch,7,b,0x4000) || d[5]) return __LINE__;
            memcpy(page,saved,sizeof saved);
        }
    }
    if (scFlushOpen(p,epoch,7,b,0x4000)!=2 || a[0xde00/8]!=2 || scCompareBar())
        return __LINE__;
    static const struct { unsigned addr, value, action, stage, left, turn; } cases[]={
        {0x2804,0x2b0001,2,1,0,1}, {0x280c,0x6c0001ef,2,2,0,2},
        {0x24,0,1,7,0,7}, {0xa07880,0,6,8,0,8},
        {0x24,0,1,9,100,1609}, {0xa07824,0,7,9,1,26}
    };
    for (size_t i=0;i<sizeof cases/sizeof *cases;++i) {
        uint64_t command[]={cases[i].addr,cases[i].value,cases[i].action,cases[i].stage,
                            cases[i].left,epoch};
        uint64_t turn=cases[i].turn, grant=i<2 ? 7 : 127;
        if (!i && memcmp(command,d,sizeof command)) return __LINE__;
        memcpy(d,command,sizeof command);
        memcpy(saved,page,sizeof saved);
        if (scFlush(p,epoch,grant,b,0x4000,turn^1) || scFlush(p,epoch,grant,b,0x4000,turn+16) ||
            scFlush(p,epoch+1,grant,b,0x4000,turn) || scFlush(p,epoch,grant,p,0x4000,turn) ||
            scFlush(p,epoch,grant,b,0x4001,turn)) return __LINE__;
        for (unsigned bit=1;bit<=128;bit*=2)
            if (scFlush(p,epoch,grant^bit,b,0x4000,turn)) return __LINE__;
        for (unsigned j=0;j<6;++j) {
            d[j]^=1;
            if (scFlush(p,epoch,grant,b,0x4000,turn)) return __LINE__;
            d[j]^=1;
        }
        for (size_t j=0;j<sizeof markers/sizeof *markers;++j) {
            a[markers[j]/8]^=1;
            if (scFlush(p,epoch,grant,b,0x4000,turn)) return __LINE__;
            a[markers[j]/8]^=1;
        }
        if (memcmp(saved,page,sizeof saved) || scCompareBar()) return __LINE__;
    }
    /* Keep every miss below RXF_IDLE. Neither a zero count nor an
     * oversized one can consume a sample, even with its matching tag. */
    for (unsigned n=0;n<=101;n+=101) {
        d[4]=n;
        if (scFlush(p,epoch,127,b,0x4000,n*16+10) || scCompareBar()) return __LINE__;
    }
    d[4]=100;
    for (unsigned n=100;n;--n) {
        uint64_t tag=n*16;
        scSample(0x448,0);
        scSample(0x450,0x60000000|n);
        scWant[0x448/4]=0x03d07824;
        if (scFlush(p,epoch,127,b,0x4000,tag+10)!=3 || d[4]!=n-1 || scCompareBar())
            return __LINE__;
        scSample(0x448,0);
        if (scFlush(p,epoch,127,b,0x4000,tag+10) || scCompareBar() ||
            scDrainStep(p,epoch,127,3,0xa07824,10)!=(n>1)) return __LINE__;
        if (n>1) {
            scSample(0x24,0x00300040);
            if (scFlush(p,epoch,127,b,0x4000,tag+9) ||
                scFlush(p,epoch,127,b,0x4000,tag-16+9)!=7 || scCompareBar()) return __LINE__;
        }
    }
    if (scFlush(p,epoch,127,b,0x4000,10) || d[2] || scCompareBar()) return __LINE__;
    return 0;
}
