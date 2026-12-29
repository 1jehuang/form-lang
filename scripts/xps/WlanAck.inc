/* Only guest RAM. Open the real reset through scClose on a synthetic
 * completed probe. No device, clock, IRQ or posted-write completion. */
extern uint64_t scClose(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scClose");
extern uint64_t scAck(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scAck");

static _Alignas(4096) uint64_t scAckArena[0x300000/8];
static _Alignas(4096) uint32_t scAckBar[0x4000/4];
static uint32_t scAckWant[0x4000/4];

/* Fork a snapshot. On active refusal, even good inputs cannot retry the
 * same serial. Only a rejected raw sample also advances WlanReset's time. */
static int scAckFault(uint64_t rights, uint64_t now, const uint64_t *sample) {
    uint64_t *s=scAckArena+0xda00/8, saved[12], after[12];
    const uint64_t p=(uintptr_t)scAckArena, b=(uintptr_t)scAckBar;
    memcpy(saved,s,sizeof saved);
    memcpy(after,s,sizeof after);
    after[0]=0;
    after[8]=7;
    if (sample) {
        after[3]=now;
        memcpy(after+9,sample,3*sizeof *sample);
    }
    if (scAck(p,saved[1],rights,b,now,saved[8]) || memcmp(s,after,sizeof after) ||
        scAck(p,saved[1],31,b,saved[3],saved[8]) || memcmp(s,after,sizeof after) ||
        memcmp(scAckBar,scAckWant,sizeof scAckWant)) return 0;
    memcpy(s,saved,sizeof saved);
    return 1;
}

static int testWlanAck(void) {
    uint64_t *a=scAckArena, *s=a+0xda00/8;
    const uint64_t p=(uintptr_t)a, b=(uintptr_t)scAckBar, epoch=UINT64_C(0x100000053);
    const uint64_t start=UINT64_MAX-200000, last=UINT64_MAX-1;
    const uint64_t times[]={start+1,start+127,start+128,start+129,last,last};
    uint64_t want[12]={1,epoch,UINT64_MAX,start,0x100000130,3};
    a[0xd000/8]=13;
    a[0xd008/8]=epoch;
    a[0xd038/8]=0x200030003;
    a[0xd090/8]=1;
    a[0xdf00/8]=14;
    a[0xdf08/8]=b;
    s[-1]=0x12345678;
    s[12]=0x87654321;
    if (scClose(p,epoch,0,31,start,0)!=1 || memcmp(s,want,sizeof want)) return __LINE__;
    for (unsigned step=0;step<6;++step) {
        const uint64_t now=times[step];
        /* A new canary aperture per exchange makes even a zero W1C or a
         * duplicated previous write visible, without emulating hardware. */
        memset(scAckBar,0x69,sizeof scAckBar);
        memcpy(scAckWant,scAckBar,sizeof scAckBar);
        if (scAck(0,epoch,31,b,now,step) || scAck(p,epoch,31,p,now,step) ||
            scAck(p,epoch,31,b+4096,now,step) || scAck(p,epoch-1,31,b,now,step) ||
            scAck(p,epoch,31,b,now,UINT64_MAX)) return __LINE__;
        for (unsigned other=0;other<=7;++other)
            if (other!=step && scAck(p,epoch,31,b,now,other)) return __LINE__;
        const unsigned keys[]={0xd000,0xd008,0xda08,0xde00,0xdf00,0xdf08};
        for (unsigned i=0;i<sizeof keys/sizeof keys[0];++i) {
            a[keys[i]/8]^=1;
            if (scAck(p,epoch,31,b,now,step)) return __LINE__;
            a[keys[i]/8]^=1;
        }
        if (memcmp(s,want,sizeof want) || memcmp(scAckBar,scAckWant,sizeof scAckWant))
            return __LINE__;
        for (unsigned bit=1;bit<=32;bit*=2)
            if (!scAckFault(31^bit,now,0)) return __LINE__;
        if (!scAckFault(31,s[3]-1,0) || !scAckFault(31,s[2],0)) return __LINE__;
        if (step==0) {
            --s[2];
            if (!scAckFault(31,now,0)) return __LINE__;
            ++s[2];
            ++s[3];
            if (!scAckFault(31,now,0)) return __LINE__;
            --s[3];
        }
        for (unsigned stage=0;stage<=4;++stage) if (stage!=want[0]) {
            s[0]=stage;
            if (!scAckFault(31,now,0)) return __LINE__;
            s[0]=want[0];
        }
        /* Every opcode, offset and operand bit, including both high halves
         * of the second record. A bad HW record must not issue even FH. */
        for (unsigned i=4;i<(s[0]==2 ? 8u : 6u);++i) for (unsigned bit=0;bit<64;++bit) {
            s[i]^=UINT64_C(1)<<bit;
            if (!scAckFault(31,now,0)) return __LINE__;
            s[i]=want[i];
        }
        if (step==0) scAckWant[0x130/4]=3;
        if (step==1) {
            const uint64_t irq[][3]={{15,1,4},{15,0,0},{15,0,5},{15,0,UINT32_MAX},{15,0,4}};
            for (unsigned i=0;i<sizeof irq/sizeof irq[0];++i) {
                scAckBar[0x2800/4]=scAckWant[0x2800/4]=irq[i][1];
                scAckBar[0x2808/4]=scAckWant[0x2808/4]=irq[i][2];
                if (irq[i][1] || irq[i][2]!=4) {
                    if (!scAckFault(31,now,irq[i])) return __LINE__;
                } else memcpy(want+9,irq[i],sizeof irq[i]);
            }
            const uint64_t list[]={0x100002800,0,0x100002808,4};
            memcpy(want+4,list,sizeof list);
            want[0]=2;
        }
        if (step==2) {
            scAckWant[0x2800/4]=0;
            scAckWant[0x2808/4]=4;
        }
        if (step==3) {
            const uint32_t bad[]={0,0x20,0x30,0x50,0xa5a5a5af,0x5a5a5a5f,UINT32_MAX};
            for (unsigned i=0;i<sizeof bad/sizeof bad[0];++i) {
                const uint64_t sample[]={0x110,bad[i],0};
                scAckBar[0x110/4]=scAckWant[0x110/4]=bad[i];
                if (!scAckFault(31,now,sample)) return __LINE__;
            }
            scAckBar[0x110/4]=scAckWant[0x110/4]=0x80000019;
            want[0]=3;
            want[4]=0x100002810;
            want[5]=0x8000;
            want[9]=0x110;
            want[10]=0x80000019;
            want[11]=0;
        }
        if (step==4) scAckWant[0x2810/4]=0x8000;
        if (step==5) {
            want[0]=4;
            want[9]=0x2810;
            want[10]=0x8000;
        }
        want[3]=now;
        want[8]=step+1;
        if (scAck(p,epoch,31,b,now,step)!=step+1 || memcmp(s,want,sizeof want) ||
            memcmp(scAckBar,scAckWant,sizeof scAckWant)) return __LINE__;
    }
    for (unsigned i=0;i<=7;++i) if (scAck(p,epoch,31,b,last,i)) return __LINE__;
    if (memcmp(s,want,sizeof want) || memcmp(scAckBar,scAckWant,sizeof scAckWant) ||
        s[-1]!=0x12345678 || s[12]!=0x87654321 || a[0xde00/8]!=1) return __LINE__;
    return 0;
}
