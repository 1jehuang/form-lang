#ifndef XPS_SC_RUNTIME_H
#define XPS_SC_RUNTIME_H

/* Guest only, after successful scProbeReplay and normal close. The second
 * load has its own arena, epoch, synthetic physical ranges and translations.
 * No part of the quarantined first arena is used for a device transfer. */
extern uint64_t scRuntime(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scRuntime");
static _Alignas(4096) uint8_t scSecond[0x300000];
static _Alignas(4096) uint64_t scSecondTables[0x5000/8];

static int scRuntimeOpen(const uint64_t *board, const void *fw, size_t bytes,
                         const uint64_t *caps, const void *sku, uint64_t epoch) {
    const uint64_t a=(uintptr_t)scSecond, dma=0x2400000;
    const uint64_t grant[]={0xa3,epoch,caps[0],caps[1],caps[2],0x1100000,0x4400000,
                            a,0x300000,dma};
    uint64_t cfg[16];
    memcpy(cfg,board,sizeof cfg);
    cfg[12]=dma;
    cfg[15]=epoch;
    if (scPrepare((uintptr_t)cfg,sizeof cfg,(uintptr_t)fw,bytes,a,sizeof scSecond)!=a+0xd000 ||
        !scPowerUp(scSecond,epoch) || scBind(a,epoch,(uintptr_t)scBar,(uintptr_t)grant,
            (uintptr_t)scSecondTables,sizeof scSecondTables)!=grant[5]) return __LINE__;
    uint32_t alive[40]={156,0x80000001,0xcafe};
    const uint32_t pnvm[]={8,0x80000cfe,0}, init[]={4,0x203};
    const unsigned counts[]={0x1400,4,2,0x200,1,0x100,0x301,0x101,0x100};
    memcpy(alive+31,sku,12);
    for (unsigned step=0;step<9;++step) {
        if (step==6) scComplete(scSecond,0,64,alive,sizeof alive);
        if (step==7) scComplete(scSecond,1,11,pnvm,sizeof pnvm);
        if (step==8) scComplete(scSecond,2,1,init,sizeof init);
        int err=scBatch(scSecond,epoch,step,dma,counts[step]);
        if (err) return 100*step+err;
    }
    return 0;
}

/* Prepare one isolated arrival or post on the RAM aperture. */
static void scRuntimePending(unsigned step) {
    const uint32_t phy[]={4,0x1016a}, complete[]={4,0x80000004}, ant[]={4,0x20198};
    if (step==10) scComplete(scSecond,3,2,phy,sizeof phy);
    if (step==11) scComplete(scSecond,4,3,complete,sizeof complete);
    if (step==13) scComplete(scSecond,5,4,ant,sizeof ant);
    scSample(0x2800,0);
    scSample(0x2808,0);
    scSample(0x2810,0);
}

/* The old synthetic NVM fixture has TX=A, RX=A|B. In the real-image guest
 * only firmware bytes are real. No antenna policy or IRQ is observed. */
static int scRuntimeReplay(const uint8_t *old, const uint64_t *board, const void *fw,
                           size_t bytes, const uint64_t *caps, const void *sku,
                           const uint32_t *phy) {
    const uint64_t epoch=board[15]+4096, a=(uintptr_t)scSecond, bar=(uintptr_t)scBar;
    const uint64_t grant=0x61f1f, pending=0x100030002, retired=0x200030003;
    const uint64_t handoff[]={3,board[15]}, phase[]={9,10,11,12,13};
    const uint32_t adjusted[]={0x1016a,28,(phy[0]&0xff00ffff)|0x310000,
                               phy[1],phy[2],0,0,0,0};
    const uint32_t cmd[]={0x20198,4,1}, tfd[64]={0xc0001,0x0240b080};
    uint8_t original[4096], before[4096], *s=scSecond+0xd000;
    memcpy(original,old+0xd000,sizeof original);
    int err=scRuntimeOpen(board,fw,bytes,caps,sku,epoch);
    if (err) return 1000+err;
    for (unsigned step=9;step<=13;++step) {
        /* Last allowed microsecond for the antenna response. */
        const uint64_t now=step==13 ? 3999999 : 2000000+step-9;
        const int post=step==9 || step==12;
        const uint64_t note[]={post ? 16 : 0,now,step==9 ? (uintptr_t)old : 0,
                               step==9 ? board[15] : 0};
        const uint64_t tick[]={now,4000000}, next=step+1;
        scRuntimePending(step);
        memcpy(before,s,sizeof before);
        if (scRuntime(a,epoch+1,step,grant,bar,0) || scRuntime(a,epoch,step+1,grant,bar,0) ||
            memcmp(before,s,sizeof before) || scCompareBar()) return __LINE__;
        if (post) scWant[0x460/4]=step==9 ? 2 : 3;
        else scWant[0x2810/4]=1;
        if (scRuntime(a,epoch,step,grant,bar,(uintptr_t)note)!=(post ? 1u : 0x100u) ||
            scCompareBar() || memcmp(s,phase+(step-9),8) || memcmp(s+0xf00,&next,8) ||
            memcmp(s+144,handoff,sizeof handoff) || memcmp(s+160,tick,sizeof tick) ||
            memcmp(s+0x400,original+0x400,512) || memcmp(old+0xd000,original,sizeof original) ||
            memcmp(scSecond+0xb040,adjusted,sizeof adjusted)) return __LINE__;
        if (step==12 && (memcmp(s+56,&pending,8) || s[256]!=12 ||
            memcmp(scSecond+0xb080,cmd,sizeof cmd) || memcmp(scSecond+0x3200,tfd,sizeof tfd)))
            return __LINE__;
        if (step==13 && (memcmp(s+56,&retired,8) || s[256] || s[272] ||
            scSecond[0x39018]!=6 || scSecond[0x3901a]!=70)) return __LINE__;
        memcpy(before,s,sizeof before);
        scSample(post ? 0x460 : 0x2810,0xa55a1234);
        if (scRuntime(a,epoch,step,grant,bar,(uintptr_t)note) || memcmp(before,s,sizeof before) ||
            scCompareBar()) return __LINE__;
    }
    if (scService(a,epoch,12,0x31f1f,bar,16) || scCompareBar()) return __LINE__;
    return scCloseReplay(scSecond,epoch);
}

#endif
