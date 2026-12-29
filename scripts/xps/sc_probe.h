#ifndef XPS_SC_PROBE_H
#define XPS_SC_PROBE_H

#include "sc_close.h"

extern uint64_t scProbe(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scProbe");
extern uint64_t scHalt(uint64_t,uint64_t) __asm__("fk_2_scHalt");

/* Disposable guest only, after scSerial success. Even with a real image,
 * the interrupt, NVM contents and stop acknowledgements are synthetic. */
static int scProbeReplay(uint8_t *a, uint64_t epoch, uint64_t dma, unsigned fault) {
    const uint64_t p=(uintptr_t)a, ready=0x11f1f, gp=0x08300040;
    const uint32_t cmd[]={0x20c02,4,0}, tfd[64]={0xc0001,(uint32_t)(dma+0xb080)};
    const uint64_t issued[]={0x100030002,0x100000460,3}, armed[]={12,epoch,0};
    const uint64_t retired=0x200030003, published[]={12,3};
    const uint64_t rearm[]={0,epoch,0,0,0x100002810,1};
    const uint64_t staged=UINT64_C(0x800000000000040f);
    const uint64_t queue[]={dma+0x40000,~staged,staged,0x100460006};
    const uint64_t refill[]={4,dma+0x43000};
    /* Distinct TX/RX masks. Do not copy board type or profile four. */
    uint32_t packet[124]={492,0x20c02,0,0x02ab1234,0x1f,1,3,1,3,1,9,0x11,0xdeadbeef};
    const uint32_t result[128]={3,0x1f,1,3,1,0x1234,1,9,0x11};
    uint64_t rx[3]={0};
    for (unsigned phase=11;phase<=12;++phase) {
        uint64_t rights=ready, status=gp, sample=0;
        if (phase==11) {
            /* Fault 1 advertises the wrong reply ABI in the input image. */
            if (fault==2) rights=0x1f1f;
            if (fault==3) sample=(uintptr_t)rx;
            if (fault==4) scComplete(a,5,4,packet,sizeof packet); /* premature */
        } else {
            sample=(uintptr_t)rx;
            switch (fault) {
                case 5: sample=0; break;
                case 6: status^=1<<27; break;       /* RF kill */
                case 7: rx[1]=1; break;             /* Q0 not auto-cleared */
                case 8: rx[0]=15; break;            /* wrong vector */
                case 9: packet[0]--; break;         /* short reply */
                case 10: packet[1]^=1<<16; break;   /* wrong sequence */
                case 11: packet[8]=116; break;      /* too many profiles */
            }
            /* Missing, repeated RBID, or two pending completions. */
            if (fault!=12) scComplete(a,5,fault==13 ? 3 : 4,packet,sizeof packet);
            if (fault==14) scComplete(a,6,5,packet,sizeof packet);
        }
        uint8_t before[0x600];
        memcpy(before,a+0xd000,sizeof before);
        if (scProbe(p,epoch+1,phase,ready,gp,sample) ||
            scProbe(p,epoch,phase==11 ? 12 : 11,ready,gp,sample) ||
            memcmp(before,a+0xd000,sizeof before)) return __LINE__;
        if (fault && (phase==12 || fault<=4)) {
            uint64_t n=scProbe(p,epoch,phase,rights,status,sample);
            /* Active refusals halt without retiring HCMD or publishing NVM. */
            static const uint32_t blank[64]={0};
            if (n || a[0xd000] || scProbe(p,epoch,phase,ready,gp,sample) ||
                memcmp(a+0xd038,before+0x38,24) || memcmp(a+0xd090,before+0x90,8) ||
                memcmp(a+0xd400,before+0x400,512)) return __LINE__;
            if (phase==11 && (memcmp(a+0xb080,blank,sizeof cmd) ||
                memcmp(a+0x3200,blank,sizeof tfd))) return __LINE__;
            /* Incomplete probes do not qualify for the normal close path. */
            if (scClose(p,epoch,0,31,0,0) || a[0xde00]!=5 || a[0xda00] ||
                a[0xdc10] || a[0xd810]) return __LINE__;
            return 0;
        }
        int err=scBatch(a,epoch,phase+1,dma,phase==11 ? 1 : 0x100);
        if (err) return 300+err;
        if (phase==11) {
            if (a[0xd000]!=12 || memcmp(a+0xd038,issued,sizeof issued) ||
                memcmp(a+0xd100,armed,sizeof armed) || memcmp(a+0xb080,cmd,sizeof cmd) ||
                memcmp(a+0x3200,tfd,sizeof tfd)) return __LINE__;
        } else if (a[0xd000]!=13 || memcmp(a+0xd038,&retired,8) ||
                   memcmp(a+0xd088,published,sizeof published) ||
                   memcmp(a+0xd100,rearm,sizeof rearm) || memcmp(a+0x39000,queue,sizeof queue) ||
                   memcmp(a+0x10450,refill,sizeof refill) || memcmp(a+0xd400,result,sizeof result))
            return __LINE__;
    }
    if (scProbe(p,epoch,12,ready,gp,(uintptr_t)rx) || scProbe(p,epoch,13,ready,gp,0) ||
        scHalt(p+0xd000,epoch+1) || a[0xd000]!=13) return __LINE__;
    return scCloseReplay(a,epoch);
}

#endif
