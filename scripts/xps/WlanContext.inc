/* Compare the entire 104-byte boot context and 1724-byte scratch area
 * including the reserved fields, not just a few sentinel values. */
extern uint64_t scClear(uint64_t) __asm__("fk_1_scClear");
extern uint64_t scCopy(uint64_t,uint64_t,uint64_t) __asm__("fk_3_scCopy");
extern uint64_t scGroup(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scGroup");
extern uint64_t scContext(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_scContext");
static _Alignas(4096) uint8_t scArena[0x300000+8];

static int testWlanContext(void) {
    const uint64_t a = (uintptr_t)scArena, dma = 0x2000000;
    const uint32_t context[26] = {[2]=0x02002000,[4]=0x02038000,[6]=0x02002800,
        [8]=0x02002c00,[13]=0x02003000,[15]=0x02030000,[17]=0x000d0004,
        [22]=0x02001000,[24]=1660};
    const uint32_t scratch[431] = {0x480,431,0xf0000,0x110,[12]=0x02010000,
        [19]=0x05040201,[20]=0x23};
    memset(scArena,0xa5,sizeof scArena);
    if (scClear(a)!=1 || scContext(a,dma,0,1)) return __LINE__;
    for (size_t i=0;i<sizeof scArena;++i)
        if (scArena[i] != (i<0x300000 ? 0 : 0xa5)) return __LINE__;
    if (scContext(a,dma,0x2305040201,0x110)!=1 ||
        memcmp(scArena,context,sizeof context) ||
        memcmp(scArena+4096,scratch,sizeof scratch)) return __LINE__;
    uint64_t entries[4] = {4,4,0,32768}, table[3] = {0,0,0x4567};
    uint32_t *fw = (uint32_t *)(scArena + 0x80000);
    for (unsigned i=0;i<8192;++i) fw[i]=i^0x53005300;
    uint64_t dst=a+0xa0000, src=(uintptr_t)fw, ent=(uintptr_t)entries;
    if (scCopy(dst,src,0) || scCopy(dst,src,32769) || scCopy(dst,src,3) ||
        scGroup(src,ent,65,dst,dma,(uintptr_t)table) ||
        scGroup(src,ent,0,dst,dma,(uintptr_t)table) || table[0]) return __LINE__;
    entries[3]=32767;
    if (scGroup(src,ent,2,dst,dma,(uintptr_t)table) ||
        table[0]!=dma || table[1] || *(uint32_t *)(dst+32768)) return __LINE__;
    entries[3]=32768;
    if (scGroup(src,ent,2,dst,dma,(uintptr_t)table)!=1 ||
        table[0]!=dma || table[1]!=dma+32768 || table[2]!=0x4567 ||
        memcmp((void *)dst,fw+1,4) || *(uint32_t *)(dst+4) ||
        memcmp((void *)(dst+32768),fw,32768) || *(uint32_t *)(dst+65536)) return __LINE__;
    return 0;
}
