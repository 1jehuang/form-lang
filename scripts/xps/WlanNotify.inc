#include "sc_replay.h"

static int testWlanNotify(void) {
    uint32_t fw[sizeof scTestImage/4 - 2 + 176];
    uint32_t *rows=fw+sizeof scTestImage/4-2;
    memcpy(fw,scTestImage,sizeof scTestImage-8);
    rows[-1]=scPnSample(rows);
    if (rows[-1]!=704) return __LINE__;
    const uint32_t *r=rows+22*6;
    for (int fault=0;fault<=13;++fault) {
        uint64_t a=(uintptr_t)scArena;
        if (scPrepare((uintptr_t)scBoard,128,(uintptr_t)fw,sizeof fw,a,0x300000)!=a+0xd000)
            return __LINE__;
        if (!scMapRadio(scArena,9,scBoard[12],scCap)) return __LINE__;
        int failed=scEpisode(scArena,9,scBoard[12],r+2,r+16,4,r+20,8,fault);
        if (failed) return failed+1000*(fault+1);
    }
    return 0;
}
