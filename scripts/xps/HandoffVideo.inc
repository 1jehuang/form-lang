/* x64 little-endian, Form two-word ABI (rdi,rsi -> rax), not EFIAPI.
 * nxVideo(mode,out): UEFI 2.11 GOP MODE offsets 0/4 MaxMode/Mode,
 * 8 Info, 16 SizeOfInfo, 24 FrameBufferBase, 32 FrameBufferSize.
 * Stable readable non-null mode/info, private writable 64-byte out.
 * Requires current index in range, >=36 bytes of Info version 0,
 * 640 <= width <= pitch <= 65536, 400 <= height <= 65536,
 * format 0 RGB or 1 BGR, aligned nonzero base, full padded image,
 * no range wrap. Returns 1 with descriptor checked below, else 0.
 * nxPresent(out,src): unchanged successful descriptor, disjoint backed
 * 640x400 u32 00RRGGBB source and mapped writable framebuffer. Returns
 * 1 after copy, 0 for null or wrapping source or null descriptor.
 * Mapping, ownership and display visibility are not established here.
 */
extern uint64_t nxVideo(uint64_t,uint64_t) __asm__("fk_2_nxVideo");
extern uint64_t nxPresent(uint64_t,uint64_t) __asm__("fk_2_nxPresent");
static int testHandoffVideo(void) {
    static uint32_t fb[405][656], src[400][640];
    uint32_t info[9] = {0,645,405,0,0,0,0,0,656};
    uint64_t base = (uint64_t)(uintptr_t)fb;
    uint64_t mode[5] = {1,(uint64_t)(uintptr_t)info,sizeof info,base,sizeof fb};
    uint64_t d[8] = {0};
    uint64_t m = (uint64_t)(uintptr_t)mode, out = (uint64_t)(uintptr_t)d;
    uint64_t s = (uint64_t)(uintptr_t)src;
    if (nxVideo(0,out) || nxVideo(m,0)) return __LINE__;
    for (unsigned y=0;y<400;y++) for (unsigned x=0;x<640;x++)
        src[y][x] = (0x123456u + y*12347u + x*763u) & 0xffffffu;
    for (unsigned fmt=0;fmt<2;fmt++) {
        info[3] = fmt;
        memset(fb,0xa5,sizeof fb);
        if (nxVideo(m,out)!=1) return __LINE__;
        if (d[0]!=base || d[1]!=base+sizeof fb || d[2]!=645 || d[3]!=405 ||
            d[4]!=656 || d[5]!=fmt || d[6]!=(uint64_t)(uintptr_t)&fb[2][2] || d[7]) return __LINE__;
        if (nxPresent(out,0) || nxPresent(out,UINT64_MAX-3) || nxPresent(0,s)) return __LINE__;
        if (nxPresent(out,s)!=1) return __LINE__;
        for (unsigned y=0;y<405;y++) for (unsigned x=0;x<656;x++) {
            uint32_t expected = 0xa5a5a5a5u;
            if (y>=2 && y<402 && x>=2 && x<642) {
                uint32_t v=src[y-2][x-2];
                expected = fmt ? v : ((v%256)*65536 + (v&65280) + v/65536);
            }
            if (fb[y][x]!=expected) return __LINE__;
        }
    }
    const uint64_t badMode[][2] = {{0,0},{0,0x100000001ULL},{1,0},{2,35},
        {2,UINT64_MAX},{3,0},{3,base+1},{3,UINT64_MAX-3},{4,sizeof fb-1}};
    for (size_t i=0;i<sizeof badMode/sizeof badMode[0];i++) {
        size_t k=badMode[i][0];
        uint64_t saved=mode[k];
        mode[k]=badMode[i][1];
        if (nxVideo(m,out)) return __LINE__;
        mode[k]=saved;
    }
    const uint32_t badInfo[][2] = {{0,1},{1,639},{2,399},{2,65537},{3,2},{3,3},{8,644},{8,65537}};
    for (size_t i=0;i<sizeof badInfo/sizeof badInfo[0];i++) {
        size_t k=badInfo[i][0];
        uint32_t saved=info[k];
        info[k]=badInfo[i][1];
        if (nxVideo(m,out)) return __LINE__;
        info[k]=saved;
    }
    info[1]=info[8]=640;
    info[2]=400;
    mode[4]=sizeof src;
    if (nxVideo(m,out)!=1 || d[6]!=base || d[1]!=base+sizeof src) return __LINE__;
    return 0;
}
