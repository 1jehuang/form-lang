static int testNvmPacket(void) {
    extern uint64_t npMake(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_6_npMake");
    extern uint64_t npOk(uint64_t,uint64_t) __asm__("fk_2_npOk");
    static _Alignas(4096) unsigned char arena[12288];
    unsigned char *packet = arena + 4096;
    uint64_t p = (uintptr_t)packet, b = (uintptr_t)arena;
    memset(arena, 0xa5, sizeof arena);
    for (unsigned i = 0; i < 4; ++i) {
        uint64_t kind = i == 0 || i == 3 ? 3 : i;
        uint64_t ns = kind == 1 ? 0 : 0xfffffffeu;
        uint64_t size = i == 0 ? 512 : 4096;
        uint64_t lba = kind == 3 ? UINT64_C(0x12345678abcdef01) : 0;
        uint64_t buf = i & 1 ? b+8192 : b;
        unsigned char expected[256] = {0};
        uint64_t timeout = 30000000, cmd = p+64, cqe = p+128;
        memcpy(expected,&timeout,8);
        memcpy(expected+8,&buf,8);
        memcpy(expected+16,&size,4);
        expected[36] = kind == 3;
        memcpy(expected+40,&cmd,8);
        memcpy(expected+48,&cqe,8);
        expected[64] = kind == 3 ? 2 : 6;
        expected[68] = kind == 3 ? 0x1c : 4;
        memcpy(expected+72,&ns,4);
        if (kind == 3) memcpy(expected+84,&lba,8);
        else expected[84] = kind == 1;
        if (npMake(p,kind,ns,buf,size,lba) != 1) return __LINE__;
        if (memcmp(packet,expected,sizeof expected)) return __LINE__;
        if (arena[4095] != 0xa5 || arena[4352] != 0xa5) return __LINE__;
        if (npOk(p,size) != 1) return __LINE__;
        packet[140] = packet[141] = 255;
        packet[142] = 1;
        if (npOk(p,size) != 1) return __LINE__;
        for (unsigned bit = 1; bit < 16; ++bit) {
            uint16_t status = 1u << bit;
            memcpy(packet+142,&status,2);
            if (npOk(p,size)) return __LINE__;
        }
        packet[142] = packet[143] = 0;
        packet[16] = 1;
        if (npOk(p,size)) return __LINE__;
        memset(packet,0xff,256);
    }
    if (npMake(0,1,0,b,4096,0) || npMake(p+1,1,0,b,4096,0)) return __LINE__;
    if (npMake(p,1,0,0,4096,0) || npMake(p,1,0,b+8,4096,0)) return __LINE__;
    if (npMake(p-8,1,0,p,4096,0) || npMake(p+8,3,1,p,512,0)) return __LINE__;
    if (npMake(p,1,1,b,4096,0) || npMake(p,1,0,b,512,0)) return __LINE__;
    if (npMake(p,2,0,b,4096,0) || npMake(p,2,1,b,4096,1)) return __LINE__;
    if (npMake(p,3,0xffffffffu,b,512,0) || npMake(p,3,UINT64_MAX,b,512,0)) return __LINE__;
    if (npMake(p,3,1,b,1024,0) || npMake(p,4,1,b,512,0)) return __LINE__;
    if (npOk(0,512) || npOk(p+1,512) || npOk(p,0)) return __LINE__;
    for (unsigned i=0;i<256;++i) if (packet[i]!=255) return __LINE__;
    return 0;
}
