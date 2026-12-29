/* Synthetic ID 3 only, including nonzero constant bits, pressure, scan
 * time and bus padding. Byte positions are those of the public HID items. */
static int testPadContacts(void) {
    extern uint64_t psSample(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_psSample");
    extern uint64_t psSlot(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_psSlot");
    static const uint8_t frame[] = {
        42,0,3,
        0xe2,0,0,0,0,0,0,                    /* unconfident tip, ID 0 */
        0x17,0x08,0x07,0x77,0x03,0xde,0xad,   /* ID 5, both maxima */
        0x05,100,0,99,0,0,0,                  /* lift, ID 1 */
        0x0f,0x34,0x02,0x23,0x01,0x34,0x12,   /* ID 3 */
        0xeb,0x9a,0x01,0x04,0x03,0xff,0xff,   /* ID 2 */
        0xaa,0xbb,5,0xff
    };
    _Static_assert(sizeof frame == 42, "parallel precision report");
    uint8_t buf[65], *data = buf+1;
    uint64_t p = (uintptr_t)data;
    memset(buf,0x99,sizeof buf);
    memcpy(data,frame,sizeof frame);
    for (unsigned i=0; i<=6; ++i) {
        uint64_t expected = i == 3 ? UINT64_C(0x0123023400030103) :
                            i == 2 ? UINT64_C(0x0304019a00020103) : UINT64_C(0x0377070800050103);
        if (psSample(p,64,64,i) != expected || psSample(p,42,42,i) != expected) return __LINE__;
    }
    if (psSlot(p,64,64,0) != UINT64_C(0x8000000000000002) ||
        psSlot(p,64,64,1) != UINT64_C(0x80adde0377070817) ||
        psSlot(p,64,64,4) != UINT64_C(0x80ffff0304019a0b) ||
        psSlot(p,64,64,5) || psSlot(p,64,64,UINT64_MAX)) return __LINE__;
    for (unsigned i=0; i<42; ++i)
        if (psSample(p,i,64,6) || psSlot(p,i,64,0)) return __LINE__;
    if (psSample(0,42,64,6) || psSample(UINT64_MAX-20,42,64,6) ||
        psSample(p,64,63,6) || psSample(p,42,4097,6) || psSample(p,42,64,7)) return __LINE__;
    /* Reject malformed trailing slots even when the first choice is valid.
     * Also reject the other report kinds, hybrid counts and wrong lengths. */
    static const uint8_t invalid[][2] = {
        {31,0x15}, {31,0x1b}, {31,0x1f}, {33,8}, {35,4}, {11,9}, {13,0x78},
        {40,6}, {40,127}, {2,2}, {2,11}, {2,58}, {0,41}, {0,43}, {1,1}
    };
    for (size_t i=0; i<sizeof invalid/sizeof invalid[0]; ++i) {
        size_t at = invalid[i][0];
        data[at] = invalid[i][1];
        if (psSample(p,64,64,5) || psSlot(p,64,64,1)) return __LINE__;
        data[at] = frame[at];
    }
    data[40] = 1;
    data[10] = 0xff;  /* uncounted junk */
    if (psSample(p,64,64,0) != 258 || psSlot(p,64,64,1)) return __LINE__;
    data[3] = 1;
    data[41] = 0xfe;
    if (psSample(p,64,64,6) != 2) return __LINE__;
    data[3] = 3;
    if (psSample(p,64,64,6) != 3) return __LINE__;
    data[40] = 0;
    if (psSample(p,64,64,6) != 2 || psSlot(p,64,64,0)) return __LINE__;
    data[0] = 0;
    if (psSample(p,2,64,6) != 1 || psSample(p,64,64,6) != 1 ||
        psSlot(p,64,64,0) || buf[0] != 0x99) return __LINE__;
    return 0;
}
