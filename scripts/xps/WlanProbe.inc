#include "sc_probe.h"

static int testWlanProbe(void) {
    /* WlanDispatch fixture plus NVM_GET_INFO v1 / response v5. */
    static const uint32_t phy[]={0x80330142,0x12345678,0x9abcdef0};
    static const uint32_t extra[]={22,12,0,0x12345678,0x9abcdef0,23,4,0x80330142,74,704};
    uint32_t fw[sizeof scTestImage/4+184];
    memcpy(fw,scTestImage,35*4);
    fw[31]=20;
    fw[35]=0x0003016a;
    memcpy(fw+37,scTestImage+35,sizeof scTestImage-39*4);
    uint32_t *end=fw+sizeof scTestImage/4-2;
    memcpy(end,extra,sizeof extra);
    uint32_t *rows=end+10;
    if (scPnSample(rows)!=704 || rows+176!=fw+sizeof fw/4) return __LINE__;
    const uint32_t *r=rows+22*6;
    uint64_t board[16], a=(uintptr_t)scArena;
    memcpy(board,scBoard,sizeof board);
    for (unsigned fault=0;fault<=14;++fault) {
        fw[36]=fault==1 ? 0x04010c02 : 0x05010c02;
        board[15]=0x100+fault;
        if (scPrepare((uintptr_t)board,128,(uintptr_t)fw,sizeof fw,a,0x300000)!=a+0xd000 ||
            !scMapRadio(scArena,board[15],board[12],scCap)) return __LINE__;
        int err=scSerial(scArena,board[15],board[12],r+2,r+16,4,r+20,8,phy,0);
        if (err) return 1000*(fault+1)+err;
        err=scProbeReplay(scArena,board[15],board[12],fault);
        if (err) return 1000*(fault+1)+500+err;
    }
    return 0;
}
