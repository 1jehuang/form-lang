#include "sc_serial.h"

static int testWlanDispatch(void) {
    /* Extend the short component fixture with PHY v3 and regular triggers. */
    static const uint32_t phy[]={0x80330142,0x12345678,0x9abcdef0};
    static const uint32_t extra[]={22,12,0,0x12345678,0x9abcdef0,23,4,0x80330142,74,704};
    uint32_t fw[sizeof scTestImage/4+183];
    memcpy(fw,scTestImage,35*4);
    fw[31]=16;
    fw[35]=0x0003016a;
    memcpy(fw+36,scTestImage+35,sizeof scTestImage-39*4);
    uint32_t *end=fw+sizeof scTestImage/4-3;
    memcpy(end,extra,sizeof extra);
    uint32_t *rows=end+10;
    if (scPnSample(rows)!=704 || rows+176!=fw+sizeof fw/4) return __LINE__;
    const uint32_t *r=rows+22*6;
    uint64_t board[16];
    memcpy(board,scBoard,sizeof board);
    for (unsigned fault=0;fault<=22;++fault) {
        uint64_t a=(uintptr_t)scArena;
        board[15]=fault+1;
        if (scPrepare((uintptr_t)board,128,(uintptr_t)fw,sizeof fw,a,0x300000)!=a+0xd000 ||
            !scMapRadio(scArena,board[15],board[12],scCap)) return __LINE__;
        int err=scSerial(scArena,board[15],board[12],r+2,r+16,4,r+20,8,phy,fault);
        if (err) return 1000*(fault+1)+err;
    }
    return 0;
}
