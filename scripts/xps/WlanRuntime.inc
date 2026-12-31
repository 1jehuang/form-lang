#include "sc_runtime.h"

/* One isolated synthetic failure per second epoch. Never deliver a good
 * command after a failed action. A stale retry must not issue anything. */
static int scRuntimeFault(const uint32_t *fw, const uint32_t *sku, unsigned fault) {
    const uint64_t a=(uintptr_t)scSecond, bar=(uintptr_t)scBar, epoch=0x2000+fault;
    uint8_t *s=scSecond+0xd000, *saved=scArena+0xd000;
    int err=scRuntimeOpen(scBoard,fw,SC_ANT_WORDS*4,scCap,sku,epoch);
    if (err) return 1000+err;
    const unsigned stop=fault<=14 ? 9 : fault<=18 ? 10 : fault==19 ? 11 : fault<=23 ? 12 : 13;
    for (unsigned i=9;i<=stop;++i) {
        const int post=i==9 || i==12;
        uint64_t note[]={post ? 16 : 0,2000000+i-9,i==9 ? (uintptr_t)scArena : 0,
                         i==9 ? scBoard[15] : 0};
        uint64_t grant=0x61f1f, p=(uintptr_t)note, port=bar;
        scRuntimePending(i);
        if (i<stop) {
            if (post) scWant[0x460/4]=i==9 ? 2 : 3;
            else scWant[0x2810/4]=1;
            if (scRuntime(a,epoch,i,grant,port,p)!=(post ? 1u : 0x100u) || scCompareBar())
                return __LINE__;
            continue;
        }
        uint8_t original[4096];
        memcpy(original,saved,sizeof original);
        switch (fault) {
            case 1: grant=0x31f1f; break;                /* probe rights */
            case 2: note[2]=a; break;                   /* arena alias */
            case 3: note[3]=epoch; break;
            case 4: note[3]++; break;
            case 5: saved[0xe00]=3; break;              /* no completed close */
            case 6: saved[0xf00]=13; break;             /* no final rearm */
            case 7: saved[0xd78]^=1; break;             /* different chip */
            case 8: saved[24]^=1; break;                /* different image */
            case 9: saved[0x400]^=1; break;             /* count disagrees */
            case 10: saved[0x408]=4; break;             /* uninstalled chain */
            case 11: memcpy(saved+16,s+16,8); break;    /* IOVA reuse */
            case 12: memcpy(saved+128,s+128,8); break;  /* table reuse */
            case 13: note[1]=UINT64_MAX-1999999; break;
            case 14: saved[152]=1; break;               /* chained runtime */
            case 15: scSample(0x24,0x00300040); break;  /* killed */
            case 16: scSecond[0x41004]=4; break;        /* not PHY */
            case 17: note[2]=(uintptr_t)scArena; break;
            case 18: p=bar; break;                      /* ticket alias */
            case 19: scSecond[0x42007]=0; break;        /* solicited INIT */
            case 20: scSecond[0x38000]=6; break;        /* premature */
            case 21: scSecond[0xb04a]^=2; break;        /* PHY vs NVM */
            case 22: port+=4096; break;                 /* changed aperture */
            case 23: note[0]=0; break;                  /* IRQ on post */
            case 24: note[1]=4000000; break;            /* expiry equality */
            case 25: note[1]=2000002; break;            /* regressing */
            case 26: note[0]=15; break;
            case 27: scSample(0x2800,1); break;
            case 28: scSample(0x2808,1); break;
            case 29: scSecond[0x43000]=3; break;       /* short header */
            case 30: scSecond[0x43006]=1; break;       /* previous sequence */
            case 31: scSecond[0x43007]=0x80; break;    /* unsolicited */
            case 32: scSecond[0x43005]=0; break;       /* legacy group */
            case 33: scSecond[0x38000]=7; break;       /* coalesced */
            case 34: scSecond[0x38000]=5; break;       /* empty */
            case 35: scSecond[0x30014]=3; break;       /* returned RBID */
            case 36: scSecond[0x38000]=5; p=0; break;  /* no IRQ, caller abort */
            default: return __LINE__;
        }
        uint8_t prior[4096], commands[192], slot[256], state[24];
        memcpy(prior,saved,sizeof prior);
        memcpy(commands,scSecond+0xb000,sizeof commands);
        memcpy(slot,scSecond+0x3200,sizeof slot);
        memcpy(state,s+56,sizeof state);
        if (scRuntime(a,epoch,i,grant,port,p) || s[0] || s[0xf00]!=15 ||
            memcmp(prior,saved,sizeof prior) || memcmp(state,s+56,sizeof state) ||
            memcmp(commands,scSecond+0xb000,sizeof commands) ||
            memcmp(slot,scSecond+0x3200,sizeof slot) || scCompareBar()) return __LINE__;
        memcpy(saved,original,sizeof original);
        memcpy(prior,s,sizeof prior);
        if (scRuntime(a,epoch,i,0x61f1f,bar,(uintptr_t)note) ||
            memcmp(prior,s,sizeof prior) || scCompareBar()) return __LINE__;
    }
    return 0;
}

static int testWlanRuntime(void) {
    uint32_t fw[SC_ANT_WORDS];
    const uint32_t *r=scAntImage(fw);
    const uint64_t a=(uintptr_t)scArena, epoch=scBoard[15], dma=scBoard[12];
    if (!r || scPrepare((uintptr_t)scBoard,128,(uintptr_t)fw,sizeof fw,a,0x300000)!=a+0xd000 ||
        !scMapRadio(scArena,epoch,dma,scCap)) return __LINE__;
    int err=scSerial(scArena,epoch,dma,r+2,r+16,4,r+20,8,scAntParams,0);
    if (err) return 1000+err;
    err=scProbeReplay(scArena,epoch,dma,0);
    if (err) return 2000+err;
    err=scRuntimeReplay(scArena,scBoard,fw,sizeof fw,scCap,r+2,scAntParams);
    if (err) return 3000+err;
    for (unsigned fault=1;fault<=36;++fault) {
        err=scRuntimeFault(fw,r+2,fault);
        if (err) return 10000*fault+err;
    }
    return 0;
}
