/* Disposable guest only. Synthetic transactions, no controller access. */
extern uint64_t tpStart(uint64_t,uint64_t,uint64_t) __asm__("fk_3_tpStart");
extern uint64_t tpEvent(uint64_t,uint64_t) __asm__("fk_2_tpEvent");
extern uint64_t pbiPump(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_pbiPump");

static _Alignas(8) uint8_t tpsState[4496];
static const uint8_t tpsReport[] = {
    0x05,0x0d,0x09,0x05,0xa1,0x01,0x85,7,
    0x05,0x0d,0x09,0x22,0xa1,0x02,0x09,0x47,0x09,0x42,0x15,0,0x25,1,
    0x75,1,0x95,2,0x81,2,0x09,0x51,0x25,0x3f,0x75,6,0x95,1,0x81,2,
    0x05,1,0x09,0x30,0x26,0xe8,3,0x75,0x10,0x81,2,0x09,0x31,0x26,0x20,3,0x81,2,0xc0,
    0x05,0x0d,0x09,0x56,0x26,0xff,0xff,0x75,0x10,0x95,1,0x81,2,0x09,0x54,0x25,1,
    0x75,8,0x81,2,0x05,9,0x09,1,0x25,1,0x75,1,0x81,2,0x75,7,0x81,3,0xc0
};
_Static_assert(sizeof tpsReport == 93, "one finger");

static uint64_t tpsWord(size_t offset) {
    uint64_t v;
    memcpy(&v,tpsState+offset,sizeof v);
    return v;
}

/* Validate both halves of each flags/length pair and the exact buffer
 * addresses before copying the synthetic response to its known span. */
static int tpsEfi(const uint8_t *w, size_t nw, const uint8_t *r, size_t nr) {
    uint64_t s = (uintptr_t)tpsState;
    if (tpsWord(64) != (uint64_t)(!!nw + !!nr)) return __LINE__;
    if (nw && (tpsWord(72) != (nw << 32) || tpsWord(80) != s+256 ||
               memcmp(tpsState+256,w,nw))) return __LINE__;
    if (nr) {
        size_t off = nw ? 88 : 72;
        if (tpsWord(off) != ((nr << 32) | 1) || tpsWord(off+8) != s+400) return __LINE__;
        memcpy(tpsState+400,r,nr);
    }
    return 0;
}

/* Consume each batch completely before the next snapshot. Withhold STOP
 * in one control even though all descriptor bytes have arrived. */
static int tpsBus(const uint8_t *w, size_t nw, const uint8_t *r, size_t nr, int noStop) {
    uint64_t p = (uintptr_t)(tpsState+192);
    size_t issued = 0, received = 0, rx = 0;
    while (issued < nw+nr) {
        if (pbiPump(p,rx ? 4 : 0,0,rx) != 1) return __LINE__;
        size_t count = nw+nr-issued;
        if (count > 16) count = 16;
        if (tpsWord(200) != count) return __LINE__;
        rx = 0;
        for (size_t i=0; i<count; ++i, ++issued) {
            uint32_t actual, expected;
            memcpy(&actual,tpsState+336+4*i,sizeof actual);
            if (issued < nw) expected = w[issued];
            else {
                expected = (nw && issued == nw) ? 0x500 : 0x100;
                tpsState[320+rx++] = r[received++];
            }
            if (issued+1 == nw+nr) expected |= 0x200;
            if (actual != expected) return __LINE__;
        }
    }
    if (pbiPump(p,(rx ? 4 : 0) | (noStop ? 0 : 512),0,rx) != (noStop ? 1u : 2u)) return __LINE__;
    if (tpsWord(200) || received != nr) return __LINE__;
    return 0;
}

static int tpsTransfer(unsigned backend, const uint8_t *w, size_t nw, const uint8_t *r, size_t nr) {
    return backend == 1 ? tpsEfi(w,nw,r,nr) : tpsBus(w,nw,r,nr,0);
}

static int tpsReject(uint64_t s, unsigned event) {
    if (tpEvent(s,event) || tpsWord(144) || tpsWord(152)) return __LINE__;
    for (unsigned i=1; i<=3; ++i)
        if (tpEvent(s,i) || tpsWord(144) || tpsWord(152)) return __LINE__;
    return 0;
}

enum tpsCase { tpsGood, tpsBadDescriptor, tpsSkipSettle, tpsSkipIRQ, tpsBadReset,
               tpsBadLayout, tpsBadInput, tpsFailure, tpsUnexpected, tpsNoStop };

static int tpsCycle(unsigned backend, enum tpsCase fault) {
    static const uint8_t addr[] = {0x34,0x12}, reportAddr[] = {0x45,0x23};
    static const uint8_t power[] = {0x67,0x45,0,8}, reset[] = {0x67,0x45,0,1};
    static const uint8_t hid[30] = {30,0,0,1,93,0,0x45,0x23,0x56,0x34,16,0,
                                   0,0,0,0,0x67,0x45,0x78,0x56,1,0,2,0,3,0};
    static const uint8_t press[16] = {12,0,7,15,100,0,200,0,1,0,1,1,0xaa};
    static const uint8_t move[16] = {12,0,7,15,201,0,119,0,2,0,1,1};
    static const uint8_t lift[16] = {12,0,7,13,201,0,119,0,3,0,1,0};
    static uint8_t response[93];
    uint64_t s = (uintptr_t)tpsState;
    int err;
    if (tpStart(s,0x1234,backend) != 1) return __LINE__;
    if (fault == tpsNoStop) {
        err = tpsBus(addr,2,hid,30,1);
        return err ? err : tpsReject(s,1);
    }
    memcpy(response,hid,30);
    if (fault == tpsBadDescriptor) response[3] = 2;
    err = tpsTransfer(backend,addr,2,response,30);
    if (err) return err;
    if (fault == tpsBadDescriptor) return tpsReject(s,1);
    if (tpEvent(s,1) != 1) return __LINE__;
    err = tpsTransfer(backend,power,4,0,0);
    if (err) return err;
    if (tpEvent(s,1) != 3) return __LINE__;
    if (fault == tpsSkipSettle) return tpsReject(s,2);
    if (tpEvent(s,3) != 1) return __LINE__;
    err = tpsTransfer(backend,reset,4,0,0);
    if (err) return err;
    if (tpEvent(s,1) != 2) return __LINE__;
    if (fault == tpsSkipIRQ) return tpsReject(s,1);
    if (tpEvent(s,2) != 1) return __LINE__;
    memset(response,0,16);
    response[2] = 0xaa; /* reset padding is not part of the length */
    err = tpsTransfer(backend,0,0,fault == tpsBadReset ? press : response,16);
    if (err) return err;
    if (fault == tpsBadReset) return tpsReject(s,1);
    if (tpEvent(s,1) != 1) return __LINE__;
    memcpy(response,tpsReport,sizeof tpsReport);
    if (fault == tpsBadLayout) response[92] = 0;
    err = tpsTransfer(backend,reportAddr,2,response,sizeof tpsReport);
    if (err) return err;
    if (fault == tpsBadLayout) return tpsReject(s,1);
    if (tpEvent(s,1) != 2) return __LINE__;
    if (tpsWord(128) != 320 || tpsWord(136) != 200 || tpsWord(144) || tpsWord(152) ||
        tpsWord(184)) return __LINE__;
    if (tpEvent(s,2) != 1) return __LINE__;
    err = tpsTransfer(backend,0,0,press,16);
    if (err) return err;
    if (tpEvent(s,1) != 2 || tpsWord(128) != 320 || tpsWord(136) != 200 ||
        tpsWord(144) != 1 || tpsWord(152) != 1 || tpsWord(160) != 3 ||
        tpsWord(168) != 100 || tpsWord(176) != 200 ||
        tpsWord(184) != UINT64_C(0x032003e80107)) return __LINE__;
    if (fault == tpsUnexpected) return tpsReject(s,99);
    if (tpEvent(s,2) != 1) return __LINE__;
    if (fault == tpsFailure) return tpsReject(s,0);
    memcpy(response,move,16);
    if (fault == tpsBadInput) response[2] = 8;
    err = tpsTransfer(backend,0,0,response,16);
    if (err) return err;
    if (fault == tpsBadInput) return tpsReject(s,1);
    /* trunc(101*640/1000) = 64, trunc(-81*400/800) = -40. */
    if (tpEvent(s,1) != 2 || tpsWord(128) != 384 || tpsWord(136) != 160 ||
        tpsWord(144) != 1 || tpsWord(152) != 1 || tpsWord(160) != 3 ||
        tpsWord(168) != 201 || tpsWord(176) != 119) return __LINE__;
    if (tpEvent(s,2) != 1) return __LINE__;
    err = tpsTransfer(backend,0,0,lift,16);
    if (err) return err;
    if (tpEvent(s,1) != 2 || tpsWord(128) != 384 || tpsWord(136) != 160 ||
        tpsWord(144) || tpsWord(152) || tpsWord(160) || tpsWord(168) ||
        tpsWord(176) || tpsWord(184)) return __LINE__;
    return 0;
}

static int testPadSession(void) {
    memset(tpsState,0,sizeof tpsState);
    for (unsigned backend=1; backend<=2; ++backend) {
        for (enum tpsCase fault=tpsGood; fault<=tpsUnexpected; ++fault) {
            int err = tpsCycle(backend,fault);
            if (err) return err;
        }
    }
    return tpsCycle(2,tpsNoStop);
}
