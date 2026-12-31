/* Freestanding caller for the read-only XPS snapshot test. Guest only.
 * All driver algorithms are in the checked Form library. The reference
 * spans are independently derived from the digest-bound installed image.
 * There is no real MMIO, DMA, IRQ delivery, RF traffic or HID input here. */
#include "guest_vectors.h"
#include "sc_attach.h"
#include "sc_serial.h"
#include "sc_probe.h"

extern uint64_t scPrepare(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scPrepare");
extern uint64_t scVersion(uint64_t,uint64_t,uint64_t) __asm__("fk_3_scVersion");
extern uint64_t psLayout(uint64_t,uint64_t) __asm__("fk_2_psLayout");
extern uint64_t vtPortOpen(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_vtPortOpen");
extern uint64_t vtPort(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_vtPort");

#include "sc_runtime.h"

static uint64_t board[16], iommu[3], directory[8+73*2];
static uint32_t calibration[8][5], phy[3];
static _Alignas(8) uint8_t image[2138140];
static uint8_t pad[853];
static _Alignas(4096) uint8_t arena[0x300000];

/* Use the snapshot itself for every simulated report-descriptor transfer.
 * The controller, HID registers, IRQs and contact frames are synthetic. */
static void psBuildReport(uint8_t *report) {
    memcpy(report,pad,sizeof pad);
}
#include "PadLink.inc"

/* The SC translation image is not a legacy root. First admit a synthetic
 * cold unit, then change only VER/CAP/ECAP to the snapshot. Neither case
 * has a grant to issue commands. No address from the snapshot is followed. */
static int legacyExclusion(void) {
    static _Alignas(4096) uint8_t pages[6][4096];
    static uint8_t saved[sizeof pages];
    uint8_t table[64]={'D','M','A','R',64,[8]=1,[36]=38,[50]=16,[52]=1,[58]=0xd9,0xfe};
    unsigned sum=0;
    for (size_t i=0;i<sizeof table;++i) sum+=table[i];
    table[9]=(uint8_t)-sum;
    uint64_t cfg[20]={0xfed90000,0x10,UINT64_C(0xc0000022660202),0xf01,0,0,0x21b,91,
                      (uintptr_t)pages,0x100000,0x5000,0x105000,0x7000,(uintptr_t)pages[5]};
    uint64_t trial[20];
    memcpy(trial,cfg,sizeof cfg);
    memset(pages,0xa5,sizeof pages);
    if (vtPortOpen((uintptr_t)table,sizeof table,0x21b,(uintptr_t)trial,sizeof trial,91)!=1 ||
        trial[14]!=1 || trial[15]!=0x100000) return __LINE__;
    memcpy(saved,pages,sizeof pages);
    if (vtPort((uintptr_t)trial,sizeof trial,91,0,(uintptr_t)pages[5],4096) ||
        trial[14]!=8 || memcmp(saved,pages,sizeof pages)) return __LINE__;
    /* A fresh fixture: even a stray table clear must be visible. */
    memset(pages,0xa5,sizeof pages);
    memcpy(saved,pages,sizeof pages);
    memcpy(cfg+1,iommu,sizeof iommu);
    memcpy(trial,cfg,sizeof cfg);
    if (vtPortOpen((uintptr_t)table,sizeof table,0x21b,(uintptr_t)trial,sizeof trial,91) ||
        memcmp(trial,cfg,sizeof cfg) || memcmp(saved,pages,sizeof pages)) return __LINE__;
    return 0;
}

static int receive(void *p, size_t n) {
    while (n) {
        long got=invoke(0,0,(long)p,n);
        if (got<=0 || (size_t)got>n) return 0;
        p=(uint8_t *)p+got;
        n-=got;
    }
    return 1;
}

static int span(uint64_t p, uint64_t n) {
    return p<sizeof image && n && n<=sizeof image-p;
}

static int partitions(void) {
    if (memcmp(arena+0xe000,directory,sizeof directory) ||
        directory[0]!=29 || directory[1]!=20 || directory[2]!=24 ||
        directory[4]!=13944 || !span(directory[3],directory[4]) ||
        memcmp(arena+0x80000,image+directory[3],directory[4])) return __LINE__;
    size_t index=0;
    const size_t tables[]={0x127c,0x107c,0x147c};
    for (unsigned i=0;i<3;++i) {
        for (unsigned j=0;j<64;++j) {
            uint64_t expected=0;
            if (j<directory[i]) {
                uint64_t offset=directory[8+2*index], n=directory[9+2*index];
                size_t dst=0xa0000+index*32768;
                if (!span(offset,n) || n>32768 || memcmp(arena+dst,image+offset,n))
                    return __LINE__;
                for (size_t k=n;k<32768;++k) if (arena[dst+k]) return __LINE__;
                expected=board[12]+dst;
                ++index;
            }
            if (memcmp(arena+tables[i]+j*8,&expected,8)) return __LINE__;
        }
    }
    if (index!=73 || directory[6]!=968 || !span(directory[5],directory[6])) return __LINE__;
    const uint8_t *versions=image+directory[5];
    for (unsigned i=0;i<242;++i) {
        uint32_t pair;
        memcpy(&pair,versions+i*4,4);
        if (scVersion((uintptr_t)versions,968,pair&65535)!=(0x10000|(pair>>16)))
            return __LINE__;
    }
    return 0;
}

static int replay(void) {
    uint8_t extra;
    if (!receive(board,sizeof board) || !receive(iommu,sizeof iommu) ||
        !receive(directory,sizeof directory) || !receive(calibration,sizeof calibration) ||
        !receive(phy,sizeof phy) || !receive(image,sizeof image) || !receive(pad,sizeof pad) ||
        invoke(0,0,(long)&extra,1)!=0) return __LINE__;
    if (psLayout((uintptr_t)pad,sizeof pad)!=0x037707080503) return __LINE__;
    int port=legacyExclusion();
    if (port) return 5000+port;
    int link=testPadLink();
    if (link) return 6000+link;
    for (unsigned i=0;i<8;++i) {
        const uint32_t *c=calibration[i];
        if (!span(c[0],12) || !span(c[1],c[2]) || !span(c[3],c[4]) ||
            c[2]>4096 || c[4]>32768) return __LINE__;
        /* Probe epoch i+1. Runtime uses i+4097 and its own arena. */
        board[15]=i+1;
        if (scPrepare((uintptr_t)board,128,(uintptr_t)image,sizeof image,
                      (uintptr_t)arena,sizeof arena)!=(uintptr_t)arena+0xd000) return __LINE__;
        int err=partitions();
        if (err) return 1000+err;
        if (!scMapRadio(arena,board[15],board[12],iommu)) return __LINE__;
        err=scSerial(arena,board[15],board[12],image+c[0],image+c[1],c[2],
                      image+c[3],c[4],phy,0);
        if (err) return 2000+100*i+err;
        /* Only the request ABI comes from the installed firmware. */
        err=scProbeReplay(arena,board[15],board[12],0);
        if (err) return 3000+100*i+err;
        err=scRuntimeReplay(arena,board,image,sizeof image,iommu,image+c[0],phy);
        if (err) return 4000+100*i+err;
    }
    return 0;
}

__attribute__((force_align_arg_pointer,noreturn)) void _start(void) {
    int failed=replay();
    int io=row("XPS snapshot=",failed);
    finish(failed || io);
}
