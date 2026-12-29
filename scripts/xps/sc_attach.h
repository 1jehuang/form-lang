#include "sc_aperture.h"

/* Independent, synthetic hardware responses. The real-input test varies
 * PCI identity, IOMMU capabilities, firmware and HID descriptor, not CSRs,
 * ownership, memory mappings, power delivery or ROM execution. */
extern uint64_t iwpOpen(uint64_t,uint64_t,uint64_t) __asm__("fk_3_iwpOpen");
extern uint64_t iwpStep(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_iwpStep");
extern uint64_t scBind(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scBind");
static _Alignas(4096) uint64_t scTranslation[0x5000/8];

static void scComplete(uint8_t *a, unsigned idx, uint32_t id, const void *p, size_t n) {
    uint16_t head=idx+1;
    memcpy(a+0x40000+(id-1)*4096,p,n);
    memcpy(a+0x30000+idx*4,&id,4);
    memcpy(a+0x38000,&head,2);
}

static int scPowerUp(uint64_t *s, uint64_t epoch) {
    static const uint32_t events[][3]={
        {1,0,0},{2,0,0x400000},{1,0,0x400000},
        {1,0x88,0},{2,0x88,32},{1,0x100,0},{2,0x100,0x800000},
        {1,0x240,0},{2,0x240,0xffff0000},{1,0,0x400000},{2,0,0x480000},
        {1,0x3c,0},{2,0x3c,2},{1,0x24,0x08000000},{2,0x24,0x08200040},
        {1,0x24,0x08200040},{3,0x24,10},{1,0x24,0x08300040}
    };
    memset(scWindow,0xa5,sizeof scWindow);
    memcpy(scOracle,scWindow,sizeof scWindow);
    uint64_t p=(uintptr_t)s, action=iwpOpen(p,epoch,15);
    for (size_t i=0;i<sizeof events/sizeof events[0];++i) {
        const uint32_t *e=events[i];
        if (action!=e[0] || s[0]!=e[1] || (action!=1 && s[1]!=e[2])) return 0;
        if (action==3) {
            action=iwpStep(p,epoch,15,3,e[1],e[2]); /* elapsed wait only */
        } else {
            if (action==1) scSample(e[1],e[2]);
            else scWant[e[1]/4]=e[2];
            action=scClock(p,epoch,15,(uintptr_t)scBar,0x4000,action);
        }
        if (scCompareBar()) return 0;
    }
    return action==4;
}

static int scMapRadio(uint8_t *arena, uint64_t epoch, uint64_t dma, const uint64_t *iommu) {
    uint64_t power[6]={0}, a=(uintptr_t)arena;
    uint64_t g[10]={0xa3,epoch,iommu[0],iommu[1],iommu[2],0x1000000,0x4000000,
                    a,0x300000,dma};
    return scPowerUp(power,epoch) &&
        scBind(a,epoch,(uintptr_t)power,(uintptr_t)g,(uintptr_t)scTranslation,0x5000)==g[5] &&
        scTranslation[0]==0x1001003 && !scTranslation[0x3000/8+13] &&
        !scTranslation[0x3000/8+57] && arena[0xd000]==1;
}
