#include "sc_attach.h"

static const uint64_t scCap[]={0x71,0xe9de008cee690402,0x12c89804f0efda};
static int testWlanBind(void) {
    const uint64_t a=(uintptr_t)scArena, s=a+0xd000, t=(uintptr_t)scTranslation;
    const uint64_t bar=(uintptr_t)scBar;
    uint64_t g[]={0xa3,9,scCap[0],scCap[1],scCap[2],0x1000000,0x4000000,
                  a,0x300000,0x2000000};
    uint64_t grant=(uintptr_t)g, serial, identity;
    uint8_t before[4096], *ctl=scArena+0xd000;
    if (scPrepare((uintptr_t)scBoard,128,(uintptr_t)scTestImage,sizeof scTestImage,
                  a,0x300000)!=s || scKick(s,9,1,31,0x08300040,0) || ctl[0]!=8)
        return __LINE__;
    memset(scTranslation,0x7b,sizeof scTranslation);
    memcpy(before,ctl,sizeof before);
    if (scBind(a,9,bar,grant,t,0x5000) || memcmp(ctl,before,sizeof before) ||
        !scPowerUp(scArena,9)) return __LINE__;
    memcpy(before,ctl,sizeof before);
    memcpy(&serial,ctl+0xd70,8);
    memcpy(&identity,ctl+0xd78,8);
    if (serial!=0x2000 || !identity || memcmp(ctl+0xf08,&bar,8)) return __LINE__;
    for (size_t i=0;i<10;++i) {
        uint64_t flip=(i==7 || i==9) ? 0x200000 : 1;
        g[i]^=flip;
        if (scBind(a,9,bar,grant,t,0x5000)) return __LINE__;
        g[i]^=flip;
    }
    /* Reject each private terminal field, even with a valid grant. */
    const unsigned fields[]={0xd40,0xd50,0xd58,0xd68,0xd70};
    for (size_t i=0;i<sizeof fields/sizeof *fields;++i) {
        ctl[fields[i]]^=1;
        if (scBind(a,9,bar,grant,t,0x5000)) return __LINE__;
        ctl[fields[i]]^=1;
    }
    memset(ctl+0xd78,0,8);
    if (scBind(a,9,bar,grant,t,0x5000)) return __LINE__;
    memcpy(ctl+0xd78,&identity,8);
    memset(ctl+0xf08,0,8);
    if (scBind(a,9,bar,grant,t,0x5000) || scBind(a,9,0,grant,t,0x5000)) return __LINE__;
    memcpy(ctl+0xf08,&bar,8);
    /* A valid grant straddling the RAM aperture by just its final word. */
    const size_t off=4096-sizeof g+8;
    uint8_t *overlap=(uint8_t *)scWindow+off;
    memcpy(overlap,g,sizeof g);
    if (scBind(a,9,bar,(uintptr_t)overlap,t,0x5000) || memcmp(overlap,g,sizeof g))
        return __LINE__;
    memcpy(overlap,(uint8_t *)scOracle+off,sizeof g);
    if (scBind(a,8,bar,grant,t,0x5000) || scBind(a,9,bar,grant,t,0x4000) ||
        scBind(a,9,bar+4096,grant,t,0x5000) || scBind(a,9,bar+8,grant,t,0x5000) ||
        scBind(a,9,bar,grant,a,0x5000) || scBind(a,9,bar,grant,s,0x5000) ||
        scBind(a,9,bar,grant,bar,0x5000) || memcmp(ctl,before,sizeof before) ||
        scCompareBar()) return __LINE__;
    for (size_t i=0;i<sizeof scTranslation;++i)
        if (((uint8_t *)scTranslation)[i]!=0x7b) return __LINE__;
    if (scBind(a,9,bar,grant,t,0x5000)!=g[5] || ctl[0]!=1 ||
        scBind(a,9,bar,grant,t,0x5000) || memcmp(ctl+0x80,g+5,8) ||
        scCompareBar()) return __LINE__;
    return 0;
}
