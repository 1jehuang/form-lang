/* Guest-only oracle. Private RAM for both the controller and link. Every
 * operation enters plStep, never psEvent, pbiPump or the motion helpers. */
#include "PadPort.h"
extern uint64_t plStep(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_plStep");

static _Alignas(4096) uint64_t plState[4648/8 + 1];
static _Alignas(4096) uint32_t plBar[1024];
static uint64_t plTime;
enum plCase { plGood, plVendor, plProduct, plFeature, plEarlyIRQ, plAbort,
              plGetIRQ, plGetAbort, plGetLength, plGetId, plGetMouse,
              plMouse, plDuplicate, plStale, plRevoke, plBackwards, plCancel };

static uint64_t plCall(unsigned event) {
    return plStep((uintptr_t)plState,(uintptr_t)plBar,73,31,plTime++,event);
}

/* A terminal result must release contact, latch quarantine and disallow
 * a second start, even if the next call presents the original grant. */
static int plStopped(void) {
    static uint32_t before[1024];
    if (plState[0] || plState[40/8] || plState[4632/8] != 4) return __LINE__;
    for (unsigned i=144/8; i<192/8; ++i) if (plState[i]) return __LINE__;
    memcpy(before,plBar,sizeof before);
    for (unsigned i=1; i<=4; ++i) if (plCall(i)) return __LINE__;
    if (memcmp(before,plBar,sizeof before) || plState[4648/8] != 0xcc) return __LINE__;
    return 0;
}

/* Observe each DATA_CMD and supply exactly one byte at a time through the
 * register page. A ready bus alone is not a successful link completion. */
static int plTransfer(const uint8_t *wr, unsigned nw, const uint8_t *rd, unsigned nr,
                      unsigned expected, int abortMode) {
    uint64_t *d = plState+4496/8;
    uint64_t bus = (uintptr_t)plState+192, phase = plState[0];
    int feature = phase == 10 || phase == 11;
    int delayed = 0, aborted = 0;
    if (d[0] || plState[4632/8] != 1 || plState[192/8] != 1) return __LINE__;
    for (unsigned i=0; i<4096; ++i) {
        if (ppFeed(d,bus,plBar,wr,nw,rd,nr)) return __LINE__;
        if (feature && d[0] == 4 && !delayed) {
            delayed = 1;
            plBar[0x9c/4] = 1;  /* STOP observed but not yet disabled */
        }
        /* Abort in place of STOP, even with an exact four-byte reply in RAM. */
        if (abortMode && d[0] == 3 && (plBar[0x34/4] & 0x200) && !aborted) {
            aborted = 1;
            plBar[0x34/4] = 0x40;
            plBar[0x80/4] = 1;
        }
        uint64_t result = plCall(1);
        if (d[0] && result) {
            if (result != 1 || plState[0] != phase || plState[4632/8] != 1 ||
                (feature && plState[40/8]) ||
                (d[0] == 4 && plState[192/8])) return __LINE__;
            continue;
        }
        if (result != expected || plBar[1022] != nw+nr || plBar[1023] != nr ||
            plBar[0x6c/4] || plBar[0x9c/4] || plBar[0x04/4] != 0x2c) return __LINE__;
        if (abortMode) {
            if (!aborted || d[0] != 8 || d[15] != UINT64_C(0x4000000001)) return __LINE__;
        } else if (d[0] || (feature && !delayed)) return __LINE__;
        if (!result) return plStopped();
        if (plState[4632/8] != result || plState[4648/8] != 0xcc) return __LINE__;
        return 0;
    }
    return __LINE__;
}

static int plCycle(enum plCase fault) {
    static uint8_t report[853];
    static uint32_t before[1024];
    static const uint8_t addr[] = {0xa1,1}, desc[] = {0xa2,1};
    static const uint8_t power[] = {0xa5,2,0,8}, reset[] = {0xa5,2,0,1};
    static const uint8_t mode[] = {0xa5,2,0x34,3,0xa6,3,4,0,4,3};
    static const uint8_t query[] = {0xa5,2,0x34,2,0xa6,3};
    uint8_t reply[] = {4,0,4,3};
    static const uint8_t ack[64] = {0,0,0xef};
    static const uint8_t mouse[64] = {6,0,2,1,5,0xff};  /* mode not honored */
    uint8_t hid[30] = {30,0,0,1,0x55,3,0xa2,1,0xa3,1,64,0,0,0,0,0,
                       0xa5,2,0xa6,3,0xcb,6,0x1d,0xd0,0,1};
    static const uint8_t press[64] = {42,0,3,15,100,0,0x90,1,0xaa,0x55,[38]=1,0,1,1};
    uint8_t move[64] = {42,0,3,7,0x08,7,0x77,3,7,8,15,0x26,2,178,0,9,10,[38]=2,0,2,1};
    static const uint8_t lift[64] = {42,0,3,13,0x26,2,178,0,0,0,[38]=3,0,1,0};
    uint64_t s = (uintptr_t)plState, bar = (uintptr_t)plBar;
    memset(plState,0,sizeof plState);
    ppInit(plState+4496/8,plBar,73);
    plState[4624/8] = 0x01a1;
    plState[4648/8] = 0xcc;
    plTime = 10;
    if (plCall(4) != 1 || plState[48/8] != 2) return __LINE__;
    if (fault == plVendor) hid[20] ^= 1;
    if (fault == plProduct) hid[22] ^= 1;
    if (fault == plVendor || fault == plProduct) return plTransfer(addr,2,hid,30,0,0);
    if (plTransfer(addr,2,hid,30,1,0) || plTransfer(power,4,0,0,3,0)) return __LINE__;
    plTime += 100000;  /* synthetic board-qualified settling event */
    if (plCall(3) != 1 || plTransfer(reset,4,0,0,2,0)) return __LINE__;
    if (plCall(2) != 1 || plTransfer(0,0,ack,64,1,0)) return __LINE__;
    psBuildReport(report);
    if (report[652] != 0x52) return __LINE__;  /* Input Mode usage */
    if (fault == plFeature) {
        report[652] ^= 1;
        return plTransfer(desc,2,report,853,0,0);
    }
    if (plTransfer(desc,2,report,853,1,0) || plState[0] != 10 || plState[40/8]) return __LINE__;
    if (fault == plEarlyIRQ) return plCall(2) ? __LINE__ : plStopped();
    if (fault == plAbort) return plTransfer(mode,10,0,0,0,1);
    if (plTransfer(mode,10,0,0,1,0) || plState[0] != 11 || plState[40/8] ||
        (uint32_t)plState[400/8] != UINT32_MAX) return __LINE__;
    if (fault == plGetIRQ) return plCall(2) ? __LINE__ : plStopped();
    if (fault == plGetAbort) return plTransfer(query,6,reply,4,0,1);
    if (fault == plGetLength) reply[1] = 1;
    if (fault == plGetId) reply[2] = 6;
    if (fault == plGetMouse) reply[3] = 0;
    if (fault >= plGetLength && fault <= plGetMouse) return plTransfer(query,6,reply,4,0,0);
    if (plTransfer(query,6,reply,4,2,0) || plState[0] != 8 ||
        plState[40/8] != UINT64_C(0x037707080503)) return __LINE__;
    if (plCall(2) != 1) return __LINE__;
    if (fault == plMouse) return plTransfer(0,0,mouse,64,0,0);
    if (plTransfer(0,0,press,64,2,0)) return __LINE__;
    if (plState[16] != 320 || plState[17] != 200 || plState[18] != 1 ||
        plState[19] != 1 || plState[20] != 3 || plState[21] != 100 ||
        plState[22] != 400 || plState[23] != UINT64_C(0x037707080503)) return __LINE__;
    if (fault >= plStale) {
        memcpy(before,plBar,sizeof before);
        if (plStep(s,bar,fault == plStale ? 74 : 73,fault == plRevoke ? 30 : 31,
                   fault == plBackwards ? 1 : plTime++,fault == plCancel ? 0 : 2) ||
            memcmp(before,plBar,sizeof before)) return __LINE__;
        return plStopped();
    }
    if (plCall(2) != 1) return __LINE__;
    if (fault == plDuplicate) {
        move[10] = 7;
        return plTransfer(0,0,move,64,0,0);
    }
    /* Primary ID 3 changed slots. 450*640/1800=160, floor(222*400/887)=100. */
    if (plTransfer(0,0,move,64,2,0) || plState[16] != 480 || plState[17] != 100 ||
        plState[18] != 1 || plState[19] != 1 || plState[20] != 3 ||
        plState[21] != 550 || plState[22] != 178) return __LINE__;
    if (plCall(2) != 1 || plTransfer(0,0,lift,64,2,0) || plState[0] != 8 ||
        plState[16] != 480 || plState[17] != 100) return __LINE__;
    for (unsigned i=18; i<24; ++i) if (plState[i]) return __LINE__;
    return plCall(0) ? __LINE__ : plStopped();
}

static int testPadLink(void) {
    uint64_t s = (uintptr_t)plState, bar = (uintptr_t)plBar;
    memset(plState,0xcc,sizeof plState);
    if (plStep(0,bar,73,31,1,4) || plStep(s+1,bar,73,31,1,4) ||
        plStep(UINT64_MAX-7,bar,73,31,1,4) || plStep(s,s,73,31,1,4) ||
        plStep(s,s+4096,73,31,1,4)) return __LINE__;
    for (size_t i=0; i<sizeof plState/sizeof plState[0]; ++i)
        if (plState[i] != UINT64_C(0xcccccccccccccccc)) return __LINE__;
    for (enum plCase fault=plGood; fault<=plCancel; ++fault) {
        int err = plCycle(fault);
        if (err) return err;
    }
    return 0;
}
