/* No PCI access. The device can be recognized while it is owned by Linux,
 * which by itself gives this library no right to start it. */
extern uint64_t scPci(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_scPci");
extern uint64_t scSilicon(uint64_t,uint64_t) __asm__("fk_2_scSilicon");
extern uint64_t scSpace(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_scSpace");

static int testWlanCard(void) {
    const uint64_t base = 0xc81536c000;
    uint32_t cfg[16] = {0xe4408086,0x100406,0x02800001,0x00800000,
                        0x1536c004,0xc8,[11]=0x41108086};
    uint64_t p = (uintptr_t)cfg;
    if (scPci(p,64,0xa3,base,16384) != base || scPci(p,64,0xa7,base,16384) ||
        scPci(p,63,0xa3,base,16384) || scPci(p,64,0xa3,base,8192) ||
        scPci(p,64,0xa3,base-16384,16384) || scPci(UINT64_MAX,64,0xa3,base,16384))
        return __LINE__;
    const uint32_t mask[16] = {~0u,0,~0u,0x007f0000,~0u,~0u,[11]=~0u};
    for (unsigned i=0; i<16; ++i) {
        for (uint32_t bit=1; bit; bit<<=1) {
            cfg[i] ^= bit;
            if (scPci(p,64,0xa3,base,16384) != ((mask[i] & bit) ? 0 : base)) return __LINE__;
            cfg[i] ^= bit;
        }
    }
    if (scSilicon(0x480,0x113100) != 0x480 || scSilicon(0x481,0x113100) ||
        scSilicon(0x480,0x113000) || scSilicon(0x480,0x10113100) ||
        scSilicon(0x420,0x113100) || scSilicon(0x480,0x112100)) return __LINE__;
    uint64_t a = 0x800000, m = 0x300000, d = 0x7fd00000;
    if (scSpace(a,m,d,a+m,88) != 1 || scSpace(a,m,d,a-88,88) != 1 ||
        scSpace(a,m,d,a-87,88) || scSpace(a,m,d,a+m-1,88) || scSpace(a,m,d,a,88) ||
        scSpace(a,m,d+4096,a+m,88) || scSpace(a,m,d,UINT64_MAX-1,88) ||
        scSpace(a+1,m,d,4096,88) || scSpace(a,m,d+1,4096,88) ||
        scSpace(a,m-1,d,4096,88) || scSpace(a,m,d,4096,0x800001)) return __LINE__;
    return 0;
}
