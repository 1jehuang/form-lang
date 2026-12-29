/* Synthetic v5 replies. Guest-only, no devices or firmware image. */
static int testWlanNvm(void) {
    extern uint64_t scNvmInfo(uint64_t,uint64_t,uint64_t,uint64_t)
        __asm__("fk_4_scNvmInfo");
    _Alignas(8) uint32_t packet[124] = {
        492, 0x00020c02, 0, 0x02ab1234, 0x1f, 3, 3, 1, 3, 1, 9, 0x11
    };
    _Alignas(8) uint32_t result[132];
    uint32_t expected[132], saved[124];
    uint64_t p = (uintptr_t)packet, dst = (uintptr_t)(result + 2);
    memset(result,0xdd,sizeof result);
    memset(expected,0xdd,sizeof expected);
    /* Nonzero board type and unused profiles must not leak into output. */
    for (unsigned i=3; i<115; ++i) packet[9+i] = 0xdead0000u + i;
    memcpy(saved,packet,sizeof saved);
    const uint32_t sample[128] = {3,0x1f,3,3,1,0x1234,1,9,0x11};
    memcpy(expected+2,sample,sizeof sample);
    if (scNvmInfo(p,496,dst,512)!=3 || memcmp(result,expected,sizeof result) ||
        memcmp(packet,saved,sizeof packet)) return __LINE__;

    /* Touching spans in either order are not aliases. Use distinct TX/RX
       masks so a swapped-field decoder cannot pass these vectors. */
    _Alignas(8) uint32_t adjacent[252];
    packet[5] = 1;
    expected[4] = 1;
    for (unsigned order=0; order<2; ++order) {
        uint32_t *src = adjacent + (order ? 128 : 0);
        uint32_t *out = adjacent + (order ? 0 : 124);
        memcpy(src,packet,sizeof packet);
        memset(out,0xaa,512);
        if (scNvmInfo((uintptr_t)src,496,(uintptr_t)out,512)!=3 ||
            memcmp(src,packet,sizeof packet) || memcmp(out,expected+2,512)) return __LINE__;
    }

    /* All legal counts, decreasing without reinitializing the result.
       Accept FH status, single-chain operation, LAR off and zero profiles. */
    packet[0] |= 0xe7c00000u;
    packet[4] = 0xc13e;
    packet[5] = packet[6] = 2;
    packet[7] = 0;
    packet[9] = 0;
    for (unsigned count=115; count; --count) {
        packet[8] = count;
        memcpy(saved,packet,sizeof saved);
        const uint32_t fields[6] = {count,0xc13e,2,2,0,0x1234};
        memset(expected+2,0,512);
        memcpy(expected+2,fields,sizeof fields);
        memcpy(expected+8,packet+9,4*count);
        if (scNvmInfo(p,496,dst,512)!=count || memcmp(result,expected,sizeof result) ||
            memcmp(packet,saved,sizeof packet)) return __LINE__;
    }

    /* A distinct canary catches even partial writes before a refusal. */
    memset(result,0xa5,sizeof result);
    memset(expected,0xa5,sizeof expected);
    for (unsigned i=0; i<496; ++i)
        if (scNvmInfo(p,i,dst,512)) return __LINE__;
    if (scNvmInfo(p,497,dst,512) || scNvmInfo(p,496,dst,511) ||
        scNvmInfo(p,496,dst,513) || scNvmInfo(p,496,dst+1,512) ||
        scNvmInfo(0,496,dst,512) || scNvmInfo(p,496,0,512) ||
        scNvmInfo(UINT64_MAX,496,dst,512) || scNvmInfo(p,496,UINT64_MAX-7,512) ||
        scNvmInfo(p,496,p,512) || scNvmInfo(p,496,p+488,512) ||
        scNvmInfo(p,496,p-504,512)) return __LINE__;
    /* Single-bit changes in every length, queue, reserved or header bit. */
    for (unsigned bit=0; bit<32; ++bit) {
        uint32_t mask = 1u << bit;
        if (bit<22 || bit==27 || bit==28) {
            packet[0] ^= mask;
            if (scNvmInfo(p,496,dst,512)) return __LINE__;
            packet[0] ^= mask;
        }
        packet[1] ^= mask;
        if (scNvmInfo(p,496,dst,512)) return __LINE__;
        packet[1] ^= mask;
    }
    const uint32_t bad[][2] = {
        {2,1}, {2,0x80000000}, {3,0x00ab1234},
        {4,0}, {4,0x1c}, {4,0x43}, {4,0x10003},
        {5,0}, {5,1}, {5,6}, {6,0}, {6,1}, {6,0x10002},
        {7,2}, {7,0x10000}, {8,0}, {8,116}, {8,0x10001}, {8,UINT32_MAX}
    };
    for (unsigned i=0; i<sizeof bad/sizeof bad[0]; ++i) {
        unsigned word = bad[i][0];
        packet[word] = bad[i][1];
        if (scNvmInfo(p,496,dst,512)) return __LINE__;
        packet[word] = saved[word];
    }
    if (memcmp(result,expected,sizeof result) || memcmp(packet,saved,sizeof packet)) return __LINE__;
    return 0;
}
