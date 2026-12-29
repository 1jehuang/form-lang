/* Independent CSR transcript, not an MMIO adapter. */
extern uint64_t scKick(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scKick");
extern uint64_t scHalt(uint64_t,uint64_t) __asm__("fk_2_scHalt");
static int testWlanKick(void) {
    const uint64_t load[] = {0x200000118,0x2000000,0x200000120,0x2080000,
                             0x100000128,13944,0x300000000,2};
    const uint64_t rom[] = {0x10000002c,0x01010101,0x300000024,128};
    const uint64_t rfh[] = {0x100000460,0x02000040};
    uint64_t s[17] = {1,9,0x2000000,0,0,0x02000040,13944,[16]=0xface};
    uint64_t p=(uintptr_t)s, gp=0x08300040;
    if (scKick(p,8,1,31,gp,0) || scKick(p,9,2,31,gp,0) || scHalt(p,8) || s[0]!=1 || s[8])
        return __LINE__;
    if (scKick(p,9,1,31,gp,0)!=4 || memcmp(s+8,load,sizeof load) || s[0]!=2 ||
        scKick(p,9,1,31,gp,0) || s[0]!=2 || scKick(p,9,2,31,gp,0)!=2 ||
        memcmp(s+8,rom,sizeof rom) || s[0]!=3 || scKick(p,9,3,31,gp|128,1)!=1 ||
        memcmp(s+8,rfh,sizeof rfh) || s[0]!=4 || scKick(p,9,3,31,gp,1) || s[0]!=4 ||
        scHalt(p,9) || s[0]!=0 || s[16]!=0xface) return __LINE__;
    const uint64_t changes[]={1<<6,1<<20,1<<24,1<<25,1<<27,1<<28,1<<29,1u<<31,1ULL<<32};
    for (unsigned phase=1;phase<=3;++phase) {
        memset(s+8,0,64);
        for (unsigned j=0;j<sizeof changes/sizeof changes[0];++j) {
            s[0]=phase;
            if (scKick(p,9,phase,31,gp^changes[j],phase==3) || s[0] || s[8]) return __LINE__;
        }
        for (unsigned auth=0;auth<=32;++auth) {
            if (auth==31) continue;
            s[0]=phase;
            if (scKick(p,9,phase,auth,gp,phase==3) || s[0] || s[8]) return __LINE__;
        }
        for (unsigned bit=0;bit<32;++bit) {
            s[0]=phase;
            if (scKick(p,9,phase,31,gp,(phase==3)^(1u<<bit)) || s[0] || s[8])
                return __LINE__;
        }
    }
    s[0]=3;
    s[5]--;
    if (scKick(p,9,3,31,gp,1) || s[0] || s[8]) return __LINE__;
    return 0;
}
