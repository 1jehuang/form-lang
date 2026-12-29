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

static uint64_t board[16], iommu[3], directory[8+73*2];
static uint32_t calibration[8][5], phy[3];
static _Alignas(8) uint8_t image[2138140];
static uint8_t pad[853];
static _Alignas(4096) uint8_t arena[0x300000];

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
    for (unsigned i=0;i<8;++i) {
        const uint32_t *c=calibration[i];
        if (!span(c[0],12) || !span(c[1],c[2]) || !span(c[3],c[4]) ||
            c[2]>4096 || c[4]>32768) return __LINE__;
        /* Fresh synthetic ownership epoch, one per embedded SKU. */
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
    }
    return 0;
}

__attribute__((force_align_arg_pointer,noreturn)) void _start(void) {
    int failed=replay();
    int io=row("XPS snapshot=",failed);
    finish(failed || io);
}
