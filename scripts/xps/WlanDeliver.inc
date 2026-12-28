/* A synthetic, already accepted, plain unicast MPDU. No device or radio. */
static int testWlanDeliver(void) {
    extern uint64_t iwrDeliver(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
        __asm__("fk_5_iwrDeliver");
    const uint8_t addrs[18] = {2,3,4,5,6,7, 6,8,9,10,11,12, 10,11,12,13,14,15};
    const uint8_t payload[12] = {0xaa,0xaa,3,0,0,0,0x88,0xb5,0x13,0x37,0x6b,0xda};
    uint64_t words[13] = {0};
    uint8_t *desc = (uint8_t *)words;
    uint8_t receiver[12], expected[20], out[20];
    uint64_t p=(uintptr_t)desc, a=(uintptr_t)receiver, dst=(uintptr_t)(out+1);
    desc[0]=36; desc[3]=12; desc[12]=3; desc[64]=8; desc[65]=2;
    memcpy(receiver,addrs,12);
    memcpy(desc+68,addrs,18);
    memcpy(desc+88,payload,sizeof payload);
    memset(expected,0xdd,sizeof expected);
    memcpy(expected+1,addrs,6);
    memcpy(expected+7,addrs+12,6);
    memcpy(expected+13,payload+6,6);
    memset(out,0xdd,sizeof out);
    if (iwrDeliver(p,100,a,dst,18)!=18 || memcmp(out,expected,sizeof out)) return __LINE__;
    memset(expected,0x74,sizeof expected);
    memset(out,0x74,sizeof out);
    for (size_t i=0; i<12; ++i) {
        receiver[i] ^= 2;
        if (iwrDeliver(p,100,a,dst,18)) return __LINE__;
        receiver[i] ^= 2;
    }
    if (iwrDeliver(p,99,a,dst,18) || iwrDeliver(p,100,a,dst,17)) return __LINE__;
    desc[12]=1;
    if (iwrDeliver(p,100,a,dst,18)) return __LINE__;
    desc[12]=3;
    desc[68]=receiver[0]=3;
    if (iwrDeliver(p,100,a,dst,18)) return __LINE__;
    desc[68]=receiver[0]=2;
    desc[88]=0;
    if (iwrDeliver(p,100,a,dst,18) || memcmp(out,expected,sizeof out)) return __LINE__;
    return 0;
}
