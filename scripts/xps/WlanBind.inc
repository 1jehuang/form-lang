#include "sc_attach.h"

static const uint64_t scCap[]={0x71,0xe9de008cee690402,0x12c89804f0efda};
static int testWlanBind(void) {
    const uint64_t a=(uintptr_t)scArena, s=a+0xd000, t=(uintptr_t)scTranslation;
    uint64_t p[6]={0}, power=(uintptr_t)p;
    uint64_t g[]={0xa3,9,scCap[0],scCap[1],scCap[2],0x1000000,0x4000000,
                  a,0x300000,0x2000000};
    uint64_t grant=(uintptr_t)g;
    if (scPrepare((uintptr_t)scBoard,128,(uintptr_t)scTestImage,sizeof scTestImage,
                  a,0x300000)!=s || scKick(s,9,1,31,0x08300040,0) || scArena[0xd000]!=8)
        return __LINE__;
    memset(scTranslation,0x7b,sizeof scTranslation);
    if (scBind(a,9,power,grant,t,0x5000) || !scPowerUp(p,9)) return __LINE__;
    for (size_t i=0;i<10;++i) {
        uint64_t flip=(i==7 || i==9) ? 0x200000 : 1;
        g[i]^=flip;
        if (scBind(a,9,power,grant,t,0x5000)) return __LINE__;
        g[i]^=flip;
    }
    for (unsigned i=0;i<6;++i) {
        if (i==1 || i==4) continue;
        p[i]^=1;
        if (scBind(a,9,power,grant,t,0x5000)) return __LINE__;
        p[i]^=1;
    }
    if (scBind(a,8,power,grant,t,0x5000) || scBind(a,9,power,grant,t,0x4000) ||
        scBind(a,9,power,grant,a,0x5000) || scArena[0xd000]!=8) return __LINE__;
    for (size_t i=0;i<sizeof scTranslation;++i)
        if (((uint8_t *)scTranslation)[i]!=0x7b) return __LINE__;
    if (scBind(a,9,power,grant,t,0x5000)!=g[5] || scArena[0xd000]!=1 ||
        scBind(a,9,power,grant,t,0x5000) || memcmp(scArena+0xd080,g+5,8)) return __LINE__;
    return 0;
}
