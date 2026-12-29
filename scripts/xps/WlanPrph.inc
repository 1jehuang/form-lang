/* Disposable guest only. The BAR, surrounding pages and status samples
 * are ordinary private memory. No PCI mapping or access grant is made. */
extern uint64_t scPrph(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scPrph");

static int testWlanPrph(void) {
    enum { page=4096/4, words=0x4000/4, count=words+3*page };
    static _Alignas(4096) uint32_t mem[count];
    static uint32_t expected[count];
    /* Require page alignment but deliberately not 16 KiB alignment. */
    size_t start=((uintptr_t)(mem+page) & 0x3fff) ? page : 2*page;
    uint32_t *bar=mem+start, *want=expected+start;
    uint64_t p=(uintptr_t)bar;
    const struct { uint32_t op,addr,value; } records[]={
        {4,0xa05c00,1u<<25}, {4,0xa05c04,1u<<20}, {6,0xa07880,0}, {7,0xa07824,0}
    };
    const uint32_t status[]={0,1,0x60000000,0x80000000,0x89abcdef,0xa5a5a5a0,0x5a5a5a5f,~0u};
    for (size_t i=0;i<sizeof records/sizeof records[0];++i) {
        uint64_t op=records[i].op, addr=records[i].addr, value=records[i].value;
        uint32_t selector=((addr+0x300000)&0xffffff) | (3u<<24);
        for (unsigned n=0;n<count;++n) mem[n]=expected[n]=0xb16b00b5u ^ (n*0x01010101u);
        if (scPrph(0,0x4000,31,op,addr,value) ||
            scPrph(0x7fffffffd000,0x4000,31,op,addr,value) ||
            scPrph(0xfffffffffffff000,0x4000,31,op,addr,value) ||
            scPrph(p,0x3fff,31,op,addr,value) || scPrph(p,0x4000,0,op,addr,value) ||
            scPrph(p,0x4000,31,op,addr+0x300000,value) ||
            scPrph(p,0x4000,31,op,selector,value) ||
            scPrph(p,0x4000,31,op,addr&0xfffff,value)) return __LINE__;
        /* All fields are full-width inputs, including the zero read operand. */
        for (uint64_t bit=1;bit;bit<<=1) {
            if ((bit<4096 && scPrph(p|bit,0x4000,31,op,addr,value)) ||
                scPrph(p,0x4000^bit,31,op,addr,value) ||
                scPrph(p,0x4000,31^bit,op,addr,value) ||
                scPrph(p,0x4000,31,op^bit,addr,value) ||
                scPrph(p,0x4000,31,op,addr^bit,value) ||
                scPrph(p,0x4000,31,op,addr,value^bit)) return __LINE__;
        }
        for (size_t j=0;j<sizeof records/sizeof records[0];++j) {
            if ((records[j].op!=op && scPrph(p,0x4000,31,records[j].op,addr,value)) ||
                (records[j].addr!=addr && scPrph(p,0x4000,31,op,records[j].addr,value)) ||
                (records[j].value!=value && scPrph(p,0x4000,31,op,addr,records[j].value)))
                return __LINE__;
        }
        /* Legacy MSI, reset handshake and pre-AX210 RFH must stay out. */
        if (scPrph(p,0x4000,31,4,0xa05c00,1u<<24) || scPrph(p,0x4000,31,4,0xa05c04,3) ||
            scPrph(p,0x4000,31,6,0xa09820,0) || scPrph(p,0x4000,31,7,0xa09808,0) ||
            memcmp(mem,expected,sizeof mem)) return __LINE__;
        if (op!=7) {
            want[0x444/4]=selector;
            want[0x44c/4]=value;
            if (scPrph(p,0x4000,31,op,addr,value)!=1 || memcmp(mem,expected,sizeof mem))
                return __LINE__;
        } else {
            for (size_t j=0;j<sizeof status/sizeof status[0];++j) {
                bar[0x448/4]=~selector;
                want[0x448/4]=selector;
                bar[0x450/4]=want[0x450/4]=status[j];
                uint64_t tag=UINT64_C(0x100000000) | status[j];
                if (scPrph(p,0x4000,31,op,addr,value)!=tag || memcmp(mem,expected,sizeof mem))
                    return __LINE__;
            }
        }
    }
    return 0;
}
