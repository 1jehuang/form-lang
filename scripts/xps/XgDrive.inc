/* Guest only. The BAR, PCI header, Identify responses and completions
 * below are private RAM. No device attachment or hardware measurements. */
#include "xg_fixture.h"
extern uint64_t xgPreflight(uint64_t,uint64_t) __asm__("fk_2_xgPreflight");
extern uint64_t xgGrant(uint64_t,uint64_t,uint64_t) __asm__("fk_3_xgGrant");
extern uint64_t xgStride(uint64_t,uint64_t) __asm__("fk_2_xgStride");
extern uint64_t xgCtrl(uint64_t,uint64_t) __asm__("fk_2_xgCtrl");
extern uint64_t xgNamespace(uint64_t,uint64_t) __asm__("fk_2_xgNamespace");
extern uint64_t xgVerify(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_xgVerify");
extern uint64_t xgDrive(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_6_xgDrive");

static _Alignas(4096) uint64_t xgvState[512], xgvBar[2048], xgvArena[7][512];
static const uint64_t xgvSize = UINT64_C(8001573552);
static const uint64_t xgvCap = UINT64_C(0x200100003f);

static void xgvInit(uint32_t version, unsigned dstrd) {
    xgvGrant(xgvState, (uintptr_t)xgvBar, (uintptr_t)xgvArena, 0x3004000, 17);
    xgvState[24] |= UINT64_C(4) << 32;
    memset(xgvBar, 0, sizeof xgvBar);
    memset(xgvArena, 0xa5, sizeof xgvArena);
    xgvBar[0] = xgvCap | ((uint64_t)dstrd << 32);
    xgvBar[1] = version;
}

static int testXgGrant(void) {
    uint64_t *g = xgvState, s = (uintptr_t)g;
    xgvGrant(g, (uintptr_t)xgvBar, (uintptr_t)xgvArena, 0x3004000, 17);
    if (xgPreflight(s,17) != 1 || xgGrant(s,17,255)) return __LINE__;
    g[24] |= UINT64_C(4) << 32;
    if (xgPreflight(s,17) || xgGrant(s,17,255) != 1 || xgGrant(s,16,255)
        || xgGrant(s+8,17,255) || xgGrant(0,17,255) || xgGrant(UINT64_MAX,17,255)) return __LINE__;
    /* A relocated but exactly coupled 64-bit BAR is not the old PA. */
    g[11] += UINT64_C(1) << 32;
    if (xgGrant(s,17,255)) return __LINE__;
    g[26] = g[11] | 4;
    if (xgGrant(s,17,255) != 1) return __LINE__;
    for (unsigned i=0; i<8; ++i) if (xgGrant(s,17,255^(1u<<i))) return __LINE__;
    for (unsigned i=0; i<30; ++i) {
        if (i==27 || i==28) continue;
        uint64_t flip = i == 29 ? UINT64_C(1)<<32 : 1;
        g[i] ^= flip;
        if (xgGrant(s,17,255)) return __LINE__;
        g[i] ^= flip;
    }
    const uint64_t bad[][2] = {
        {5,g[6]-0x3000}, {5,0x7fffd000}, {6,0x7fffa000}, {6,0xff000},
        {7,s}, {7,0x7fffffffa000}, {12,g[7]+0x6000}, {12,s}, {12,0x7fffffffd000},
        {9,0}, {9,0x201000}, {9,0x40000000}, {15,g[5]}, {15,g[6]+0x6000},
        {24,g[24]^(UINT64_C(0x400)<<32)}, {24,g[24]^(UINT64_C(2)<<32)},
        {25,g[25]|(UINT64_C(1)<<48)}, {26,g[11]|12}
    };
    for (unsigned i=0; i<sizeof bad/sizeof bad[0]; ++i) {
        unsigned k = bad[i][0];
        uint64_t old = g[k]; g[k] = bad[i][1];
        if (xgGrant(s,17,255)) return __LINE__;
        g[k] = old;
    }
    g[9] = 0x3fe00000;
    return xgGrant(s,17,255) == 1 ? 0 : __LINE__;
}

static void xgvController(uint32_t vs) {
    uint64_t *p = xgvArena[4];
    memset(p, 0, 4096);
    p[0] = 0x1e0f1e0f;
    memset(p+3, ' ', 40);
    const char model[] = "XG10 SED KIOXIA 4096GB";
    memcpy(p+3, model, sizeof model-1);
    memcpy(p+8, "12207101", 8);
    ((uint8_t *)p)[77] = 5;
    p[10] = vs;
    ((uint8_t *)p)[111] = 1;
    p[64] = UINT64_C(0x100004466);
}

static void xgvNamespace(unsigned fmt) {
    uint64_t *p = xgvArena[5];
    memset(p, 0, 4096);
    p[0] = p[1] = xgvSize;
    p[2] = 19;
    ((uint8_t *)p)[25] = fmt;
    ((uint8_t *)p)[26] = (fmt&15) | ((fmt&48)<<1);
    uint32_t format = 0x03090000;
    memcpy((uint8_t *)p+128+4*fmt, &format, 4);
}

static int testXgIdentify(void) {
    uintptr_t c = (uintptr_t)xgvArena[4], n = (uintptr_t)xgvArena[5];
    uint8_t *ctrl = (uint8_t *)c, *ns = (uint8_t *)n;
    if (xgStride(xgvCap,0x10401)!=4 || xgStride(xgvCap | (UINT64_C(8)<<32),0x20100)!=1024
        || xgStride(xgvCap,0x10300) || xgStride(xgvCap,0x10500) || xgStride(xgvCap,0x30000)
        || xgStride(xgvCap-1,0x10400) || xgStride(xgvCap^(UINT64_C(1)<<37),0x20000)
        || xgStride(xgvCap|(UINT64_C(1)<<48),0x20000)
        || xgStride(xgvCap|(UINT64_C(9)<<32),0x20000)) return __LINE__;
    xgvController(0x20100);
    if (xgCtrl(c,0x20100)!=1 || xgCtrl(c,0x10400)) return __LINE__;
    const unsigned reject[] = {0,2,24,33,40,48,56,64,80,512,513,516};
    for (unsigned i=0; i<sizeof reject/sizeof reject[0]; ++i) {
        ctrl[reject[i]] ^= 1;
        if (xgCtrl(c,0x20100)) return __LINE__;
        ctrl[reject[i]] ^= 1;
    }
    ctrl[77] = 20;
    if (xgCtrl(c,0x20100)) return __LINE__;
    ctrl[77] = 0; ctrl[111] = 2;
    if (xgCtrl(c,0x20100)) return __LINE__;
    for (unsigned i=0; i<64; ++i) {
        xgvNamespace(i);
        if (xgNamespace(n,0x20100)!=1 || xgNamespace(n,0x10400)!=(i<16)) return __LINE__;
        ns[128+4*i] = 1;
        if (xgNamespace(n,0x20100)) return __LINE__;
    }
    xgvNamespace(0);
    const unsigned attrs[] = {0,8,24,26,29,30,128,129,130};
    for (unsigned i=0; i<sizeof attrs/sizeof attrs[0]; ++i) {
        ns[attrs[i]] ^= 1;
        if (xgNamespace(n,0x10400)) return __LINE__;
        ns[attrs[i]] ^= 1;
    }
    ns[26] = 16;
    if (xgNamespace(n,0x20100)) return __LINE__;
    ns[26] = 128;
    if (xgNamespace(n,0x20100)) return __LINE__;
    ns[26] = 0; xgvArena[5][2] = xgvSize+1;
    return xgNamespace(n,0x20100) ? __LINE__ : 0;
}

static uint64_t xgvOp(uint64_t op, uint64_t arg, uint64_t n) {
    return xgDrive((uintptr_t)xgvState,17,255,op,arg,n);
}
static uint64_t xgvStep(void) { return xgvOp(1,0,0); }
static void xgvStatus(uint64_t status) { xgvBar[3] = status<<32; }
static uint32_t xgvBell(unsigned line) {
    uint32_t result;
    size_t stride = 4u << ((xgvBar[0] >> 32)&15);
    memcpy(&result, (uint8_t *)xgvBar + 4096 + line*stride, sizeof result);
    return result;
}
static int xgvFault(void) {
    return xgvState[32]==255 && !xgvState[39] && !xgvStep() && !xgvOp(0,3,0);
}

static int testXgControl(void) {
    xgvInit(0x10400,0);
    if (xgvOp(0,3,0)!=1 || xgvBar[1]!=UINT64_C(0xffffffff00010400)
        || xgvBar[2]!=UINT64_C(0x46000100000000) || xgvBar[4]!=UINT64_C(0x3f003f00000000)
        || xgvBar[5]!=0x2000000 || xgvBar[6]!=0x2001000) return __LINE__;
    for (unsigned i=0; i<7; ++i)
        for (unsigned j=0; j<512; ++j) if (xgvArena[i][j]) return __LINE__;
    if (xgvStep()!=1 || xgvStep()!=1 || xgvStep() || !xgvFault() || xgvBell(0)) return __LINE__;
    for (unsigned i=0; i<8; ++i) {
        xgvInit(0x20100,0);
        if (xgvOp(0,3,0)!=1) return __LINE__;
        xgvStatus(1);
        const unsigned index[] = {0,1,1,2,3,4,5,6};
        xgvBar[index[i]] ^= i==0 || i==1 || i>=6 ? 1 : UINT64_C(1)<<32;
        if (i==4) xgvStatus(3);
        if (xgvStep() || !xgvFault() || xgvBell(0)) return __LINE__;
    }
    for (unsigned i=0; i<4; ++i) {
        xgvInit(0x10400,0);
        if (i==2) xgvBar[2] = UINT64_C(1)<<32;
        if (i==3) xgvStatus(1);
        if (xgvOp(0,i==0 ? 0 : i==1 ? 0x100001 : 3,0) || !xgvFault()
            || xgvBar[4] || xgvArena[1][0]!=UINT64_C(0xa5a5a5a5a5a5a5a5)) return __LINE__;
    }
    for (unsigned i=0; i<5; ++i) {
        xgvInit(0x10400,0);
        if (xgvOp(0,3,0)!=1) return __LINE__;
        xgvStatus(1);
        if (i==0) xgvState[9] += 0x200000;
        if (i==1) xgvState[1] = 18;
        if (i==2) xgvState[16] |= 2;
        if (i==3) xgvState[24] ^= UINT64_C(4)<<32;
        if (xgDrive((uintptr_t)xgvState,i==1 ? 18 : 17,i==4 ? 254 : 255,1,0,0)
            || !xgvFault() || xgvBell(0)) return __LINE__;
    }
    return 0;
}

/* Independent SQE and CQE checks. seq counts successful commands per
 * queue, not a guest clock. Nothing here is a hardware emulator. */
static int xgvAdmin(unsigned seq) {
    const uint64_t commands[] = {6,UINT64_C(0x100000006),9,5,1,0,4};
    const uint64_t pages[] = {4,5,0,3,2,0,0};
    const uint64_t dwords[] = {1,0,7,UINT64_C(0x1003f0001),UINT64_C(0x10007003f0001),1,1};
    uint64_t want[8] = {commands[seq] | ((seq+1)<<16),0,0,0,0,dwords[seq],0,0};
    if (pages[seq]) want[3] = xgvState[9] + 4096*pages[seq];
    return xgvBell(0)==seq+1 && xgvBell(1)==seq && !memcmp(xgvArena[0]+8*seq,want,64);
}
static void xgvComplete(unsigned qid, unsigned seq, uint32_t result, uint64_t flip) {
    unsigned slot = seq%64;
    uint64_t *e = xgvArena[1+2*qid] + 2*slot;
    uint64_t phase = !(seq & 64);
    e[0] = result;
    e[1] = ((phase<<48) | ((uint64_t)(slot+1)<<32) | (qid<<16) | ((slot+1)%64)) ^ flip;
}
static int xgvBoot(unsigned phase, uint32_t vs, unsigned dstrd) {
    xgvInit(vs,dstrd);
    if (xgvOp(0,3,0)!=1) return 0;
    xgvStatus(1);
    if (xgvStep()!=1) return 0;
    for (unsigned seq=0; seq<5; ++seq) {
        if (!xgvAdmin(seq) || xgvState[32]!=seq+2 || xgvBell(2)) return 0;
        if (xgvState[32]==phase) return 1;
        if (seq==0) xgvController(vs);
        if (seq==1) xgvNamespace(vs>=0x20000 ? 35 : 1);
        xgvComplete(0,seq,0,0);
        if (xgvStep()!=(seq==4 ? 2 : 1)) return 0;
    }
    return phase==7 && xgvState[32]==7 && xgvBell(1)==5;
}

static int testXgQueue(void) {
    if (!xgvBoot(7,0x20100,8)) return __LINE__;
    for (unsigned seq=0; seq<130; ++seq) {
        unsigned slot = seq%64, next = (seq+1)%64, n = 1+seq%8;
        uint64_t lba = seq==0 ? 0 : xgvSize-n;
        if (xgvOp(2,lba,n)!=1 || xgvState[39] || xgvBell(2)!=next || xgvBell(3)!=slot) return __LINE__;
        uint64_t want[8] = {UINT64_C(0x100000002)|((slot+1)<<16),0,0,0x2006000,0,lba,n-1,0};
        if (memcmp(xgvArena[2]+8*slot,want,64)) return __LINE__;
        if (!seq) {
            for (unsigned i=0; i<8; ++i) {
                want[i] ^= i ? 1 : 3; /* READ -> WRITE or a changed payload */
                if (xgVerify((uintptr_t)want,1,0x2006000,lba,n)) return __LINE__;
                want[i] ^= i ? 1 : 3;
            }
        }
        if (xgvStep()!=1 || xgvState[39] || xgvBell(3)!=slot) return __LINE__;
        xgvArena[6][n*64-1] = seq+701;
        xgvComplete(1,seq,0,0);
        if (xgvStep()!=3 || xgvState[39]!=n*512 || xgvBell(3)!=next
            || xgvState[32]!=7 || xgvArena[6][n*64-1]!=seq+701) return __LINE__;
    }
    const uint64_t bad[][2] = {{xgvSize,1},{xgvSize-7,8},{UINT64_MAX,1},{0,9},{0,0}};
    for (unsigned i=0; i<sizeof bad/sizeof bad[0]; ++i) {
        if (!xgvBoot(7,0x10400,0) || xgvOp(2,bad[i][0],bad[i][1]) || !xgvFault()
            || xgvBell(2) || xgvArena[2][0]) return __LINE__;
    }
    const unsigned errors[] = {0,16,32,49,57,62};
    for (unsigned i=0; i<sizeof errors/sizeof errors[0]; ++i) {
        if (!xgvBoot(7,0x10400,0) || xgvOp(2,5,1)!=1) return __LINE__;
        xgvComplete(1,0,0,UINT64_C(1)<<errors[i]);
        if (xgvStep() || !xgvFault() || xgvBell(3)) return __LINE__;
    }
    if (!xgvBoot(7,0x10400,0) || xgvOp(2,0,1)!=1) return __LINE__;
    xgvComplete(1,0,0,UINT64_C(0x1000000000001)); /* stale phase + wrong SQHD */
    if (xgvStep()!=1 || xgvStep()!=1 || xgvStep() || !xgvFault() || xgvBell(3)) return __LINE__;
    return 0;
}

static int testXgDrive(void) {
    for (unsigned i=0; i<5; ++i) {
        if (!xgvBoot(i+2,0x10400,0)) return __LINE__;
        if (i==0) { xgvController(0x10400); xgvArena[4][8]^=1; }
        if (i==1) { xgvNamespace(0); xgvArena[5][1]--; }
        xgvComplete(0,i,i==2 ? 0xffff0000 : 0,i>=3 ? UINT64_C(2)<<48 : 0);
        if (xgvStep() || !xgvFault() || xgvBell(0)!=i+1 || xgvBell(2)) return __LINE__;
    }
    /* No second READ, close or re-open while a READ is outstanding. */
    for (unsigned op=0; op<=3; ++op) {
        if (op==1) continue;
        if (!xgvBoot(7,0x10400,0) || xgvOp(2,0,1)!=1 || xgvOp(op,0,op==2)
            || !xgvFault() || xgvBell(2)!=1 || xgvBell(0)!=5 || xgvArena[2][8]) return __LINE__;
    }
    for (unsigned i=0; i<3; ++i) {
        if (!xgvBoot(7,0x10400,0) || xgvOp(3,0,0)!=1 || !xgvAdmin(5)) return __LINE__;
        xgvComplete(0,5,0,0);
        if (xgvStep()!=1 || !xgvAdmin(6)) return __LINE__;
        xgvComplete(0,6,0,0);
        if (xgvStep()!=1 || xgvBell(1)!=7 || xgvBar[2]!=(UINT64_C(0x464001)<<32)) return __LINE__;
        if (i!=2) {
            if (xgvStep()!=1) return __LINE__;
            xgvStatus(5);
            if (xgvStep()!=1) return __LINE__;
        }
        if (!i) {
            xgvStatus(1);
            if (xgvStep() || !xgvFault()) return __LINE__;
        } else {
            xgvStatus(9);
            if (xgvStep()!=4 || xgvStep() || xgvOp(2,0,1) || xgvState[32]!=13) return __LINE__;
        }
    }
    return 0;
}
