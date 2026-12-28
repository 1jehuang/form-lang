/* UEFI 2.11 2.3.4.2 X64 EFIAPI, PI 1.9 vol 5 ch 17 (I2C stack).
 * EFI_I2C_IO_PROTOCOL.QueueRequest at This+0, NOT invoked here:
 * EFI_STATUS (EFIAPI *)(const EFI_I2C_IO_PROTOCOL *This, UINTN SlaveAddressIndex,
 *   EFI_EVENT Event, EFI_I2C_REQUEST_PACKET *RequestPacket, EFI_STATUS *I2cStatus).
 * Synchronous single-address device only: RCX=This, RDX=0 (index, not bus
 * address), R8=NULL, R9=p, [entry RSP+40]=NULL, 32 bytes shadow space,
 * stack aligned 16 before call. At or below TPL_CALLBACK before ExitBootServices.
 * Only consume read data on EFI_SUCCESS in RAX. Caller verifies device,
 * controller transmit/receive/total limits and repeated START support.
 *
 * Builder is SysV, not EFIAPI. Caller owns private aligned writable p[64]
 * and disjoint backed wr[nw] initialized and rd[nr] writable, all stable
 * and exclusively reserved through synchronous return. No pointer mapping,
 * capacity or alias checks. Zero length omits a direction (pointer ignored).
 * Reject empty, active lengths outside 1..4096, null active pointers,
 * null or unaligned (8) p, or wrapping exclusive ends: 0, no stores.
 * Success returns UINTN count at +0. From +8 each 16-byte LE operation
 * has u32 flags (write 0, read 1), u32 size, u64 pointer. Write first
 * if present, then read (repeated START if both). Remaining bytes unchanged.
 * No payload accessed by builder. Count is not an EFI_STATUS.
 */
static int testPadRequest(void) {
    extern uint64_t hipPacket(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
        __asm__("fk_5_hipPacket");
    static uint64_t packet[8];
    static unsigned char out[4096], in[4096];
    const uint64_t p = (uint64_t)(uintptr_t)packet;
    const uint64_t w = (uint64_t)(uintptr_t)out, r = (uint64_t)(uintptr_t)in;
    const uint64_t cases[][2] = {{2,30},{4,0},{0,12},{2,4096},{4096,0},{0,1},{1,1}};
    memset(out, 0x55, sizeof out);
    memset(in, 0xaa, sizeof in);
    for (size_t i = 0; i < sizeof cases / sizeof *cases; ++i) {
        uint64_t a = cases[i][0], b = cases[i][1], expected[8];
        memset(expected, 0xcc, sizeof expected);
        memset(packet, 0xcc, sizeof packet);
        expected[0] = a && b ? 2 : 1;
        if (a) {
            expected[1] = a << 32;
            expected[2] = w;
        }
        if (b) {
            expected[a ? 3 : 1] = (b << 32) | 1;
            expected[a ? 4 : 2] = r;
        }
        if (hipPacket(p, a ? w : 0, a, b ? r : 0, b) != expected[0]) return __LINE__;
        if (memcmp(packet, expected, sizeof packet)) return __LINE__;
    }
    const uint64_t invalid[][5] = {
        {0,w,2,r,30},{p+1,w,2,r,30},{UINT64_MAX-63,w,2,r,30},
        {p,w,0,r,0},{p,0,2,r,30},{p,w,2,0,30},{p,0,0,0,1},
        {p,w,4097,r,30},{p,w,2,r,4097},{p,w,UINT64_MAX,r,0},
        {p,UINT64_MAX,1,r,1},{p,w,2,UINT64_MAX-29,30},{p,w,0,UINT64_MAX,1}
    };
    uint64_t before[8];
    memset(packet, 0x33, sizeof packet);
    memcpy(before, packet, sizeof packet);
    for (size_t i = 0; i < sizeof invalid / sizeof *invalid; ++i) {
        const uint64_t *v = invalid[i];
        if (hipPacket(v[0],v[1],v[2],v[3],v[4])) return __LINE__;
        if (memcmp(packet, before, sizeof packet)) return __LINE__;
    }
    for (size_t i = 0; i < sizeof out; ++i)
        if (out[i] != 0x55 || in[i] != 0xaa) return __LINE__;
    return 0;
}
