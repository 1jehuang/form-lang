extern uint64_t iwrRx(uint64_t, uint64_t) __asm__("fk_2_iwrRx");
static int testWlanRx(void) {
    static uint64_t iwrStorage[200];
    uint8_t *p = (uint8_t *)iwrStorage;
    uint64_t b = (uint64_t)(uintptr_t)p;
    memset(p, 0, sizeof iwrStorage);
    p[0] = 36; p[3] = 12; p[12] = 7; p[19] = 127;
    p[64] = 8; p[65] = 2;
    p[68] = p[74] = p[80] = 2;
    p[73] = 1; p[79] = 2; p[85] = 3;
    p[88] = p[89] = 0xaa; p[90] = 3;
    p[94] = 0x88; p[95] = 0xb5;
    p[96] = 1; p[97] = 2; p[98] = 3; p[99] = 4;
    if (iwrRx(b,100) != 36 || iwrRx(b,104) != 36) return __LINE__;
    if (iwrRx(0,100) || iwrRx(b,96) || iwrRx(b,99)) return __LINE__;
    static const uint8_t changes[][2] = {
        {0,32},{1,1},{2,32},{3,44},{3,76},{3,13},{5,32},
        {12,6},{12,5},{13,1},{14,64},{64,136},{65,6},{65,66},{86,1}
    };
    for (size_t i = 0; i < sizeof changes / sizeof changes[0]; ++i) {
        uint8_t *slot = p + changes[i][0], save = *slot;
        *slot = changes[i][1];
        if (iwrRx(b,100)) return __LINE__;
        *slot = save;
    }
    memcpy(p+101,p,100);
    if (iwrRx((uint64_t)(uintptr_t)(p+101),100)) return __LINE__;
    p[0] = 252; p[1] = 5;
    if (iwrRx(b,1596) != 1532) return __LINE__;
    p[0]++;
    if (iwrRx(b,1597)) return __LINE__;
    return 0;
}
