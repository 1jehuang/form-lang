/* Guest-only, synthetic CSR completions. All delays are events, not sleeps.
   No BAR, hardware clock or register access. */
extern uint64_t iwpOpen(uint64_t,uint64_t,uint64_t) __asm__("fk_3_iwpOpen");
extern uint64_t iwpStep(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_iwpStep");

/* Independent immediate-success transcript. Zero output marks a poll.
   Preserve unrelated bits, including RFKILL_WAKE. Final legacy bit 0 is clear. */
static const struct {
    uint32_t csr, sample, output, budget;
} iwpTrace[] = {
    {0x000,0x00000201,0x00400201,0},
    {0x000,0x00400201,0,5},
    {0x088,0x01000005,0x01000025,0},
    {0x100,0x21003004,0x21803004,0},
    {0x240,0x00121234,0xffff1234,0},
    {0x000,0x00400201,0x00480201,0},
    {0x03c,0x70000001,0x70000003,0},
    {0x024,0x0c000400,0x0c200440,0},
    {0x024,0x0c300440,0,2500}
};

/* Fork a synthetic execution at a trusted request. Refusal revokes the
   action. Even a later good echo cannot revive a stopped session. */
static int iwpRefused(const uint64_t *before, uint64_t epoch, uint64_t rights,
                      uint64_t event, uint64_t csr, uint64_t value) {
    uint64_t copy[6];
    memcpy(copy,before,sizeof copy);
    uint64_t p = (uintptr_t)copy;
    return !iwpStep(p,epoch,rights,event,csr,value) && !copy[2] &&
           !iwpStep(p,97,15,before[2],before[0],before[1]) && !copy[2] &&
           !iwpOpen(p,98,15);
}

static int testWlanPower(void) {
    uint64_t record[8] = {0x87654321,0,0,0,0,0,0,0x12345678};
    uint64_t *s = record+1, p = (uintptr_t)s;
    if (iwpOpen(0,97,15) || iwpOpen(p,0,15) || iwpStep(0,97,15,1,0,0)) return __LINE__;
    for (unsigned bit = 1; bit <= 16; bit *= 2)
        if (iwpOpen(p,97,15^bit)) return __LINE__;
    if (iwpOpen(p,97,15) != 1 || iwpOpen(p,98,15)) return __LINE__;
    for (size_t i = 0; i < sizeof iwpTrace/sizeof iwpTrace[0]; ++i) {
        uint64_t reg = iwpTrace[i].csr, read = iwpTrace[i].sample;
        uint64_t write = iwpTrace[i].output, budget = iwpTrace[i].budget;
        if (s[0] != reg || s[1] || s[2] != 1 || s[3] != i+1 || s[4] != budget || s[5] != 97)
            return __LINE__;
        if (!iwpRefused(s,98,15,1,reg,read) || !iwpRefused(s,97,15,1,reg^4,read) ||
            !iwpRefused(s,97,15,0,reg,read) || !iwpRefused(s,97,15,2,reg,read)) return __LINE__;
        for (unsigned bit = 1; bit <= 16; bit *= 2)
            if (!iwpRefused(s,97,15^bit,1,reg,read)) return __LINE__;
        if (!iwpRefused(s,97,15,1,reg,0xffffffff) ||
            !iwpRefused(s,97,15,1,reg,read+UINT64_C(0x100000000))) return __LINE__;
        for (unsigned nibble = 0; nibble < 16; ++nibble)
            if (!iwpRefused(s,97,15,1,reg,0xa5a5a5a0+nibble) ||
                !iwpRefused(s,97,15,1,reg,0x5a5a5a50+nibble)) return __LINE__;
        if (reg == 0 && !iwpRefused(s,97,15,1,reg,read|0x02000000)) return __LINE__;
        if (i == 5 && !iwpRefused(s,97,15,1,reg,0x201)) return __LINE__; /* lost owner */
        if (reg == 0x24) {
            /* RF kill, power states, master disable, reset and prior ROM start. */
            const unsigned flip[] = {27,24,25,28,29,31,7};
            for (size_t j = 0; j < sizeof flip/sizeof flip[0]; ++j)
                if (!iwpRefused(s,97,15,1,reg,read^(1u<<flip[j]))) return __LINE__;
        }
        if (write) {
            if (iwpStep(p,97,15,1,reg,read) != 2 || s[0] != reg || s[1] != write || s[2] != 2)
                return __LINE__;
            if (!iwpRefused(s,97,15,2,reg,write^1) || !iwpRefused(s,97,15,0,reg,write) ||
                !iwpRefused(s,97,15,1,reg,read) || !iwpRefused(s,97,14,2,reg,write))
                return __LINE__;
            if (iwpStep(p,97,15,2,reg,write) != 1) return __LINE__;
            continue;
        }
        /* Try immediate success, last possible success, then exact exhaustion
           on both polls. A legacy CLOCK_READY alone never advances SC. */
        uint64_t expected = reg == 0 ? 1 : 4;
        uint64_t miss = reg == 0 ? 0x201 : 0x0c200441;
        uint64_t slow[6], last[6];
        memcpy(slow,s,sizeof slow);
        for (unsigned left = budget; left; --left) {
            if (left == 1) memcpy(last,slow,sizeof last);
            if (iwpStep((uintptr_t)slow,97,15,1,reg,miss) != 3 || slow[0] != reg ||
                slow[1] != 10 || slow[2] != 3 || slow[4] != left-1) return __LINE__;
            if (left == budget && (!iwpRefused(slow,97,15,3,reg,9) ||
                !iwpRefused(slow,97,15,1,reg,read))) return __LINE__;
            if (iwpStep((uintptr_t)slow,97,15,3,reg,10) != (left > 1) ||
                slow[2] != (left > 1)) return __LINE__;
        }
        if (iwpStep((uintptr_t)slow,97,15,1,reg,read) ||
            iwpStep((uintptr_t)last,97,15,1,reg,read) != expected ||
            iwpStep(p,97,15,1,reg,read) != expected) return __LINE__;
    }
    if (s[2] != 4 || iwpStep(p,97,15,1,0x24,0x0c300440) || s[2] ||
        record[0] != 0x87654321 || record[7] != 0x12345678) return __LINE__;
    return 0;
}
