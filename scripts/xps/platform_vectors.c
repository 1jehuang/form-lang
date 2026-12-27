/* Independent test caller only. The platform algorithms and proofs are in
 * Form. Run this static init inside disposable guests, never on the host. */
#include <stddef.h>
#include <stdint.h>

void *memcpy(void *to, const void *from, size_t n) {
    uint8_t *d = to;
    const uint8_t *s = from;
    for (size_t i = 0; i < n; ++i) d[i] = s[i];
    return to;
}

void *memset(void *to, int value, size_t n) {
    uint8_t *d = to;
    for (size_t i = 0; i < n; ++i) d[i] = (uint8_t)value;
    return to;
}

int memcmp(const void *left, const void *right, size_t n) {
    const uint8_t *a = left, *b = right;
    for (size_t i = 0; i < n; ++i) if (a[i] != b[i]) return (int)a[i] - b[i];
    return 0;
}

#include "CoreMap.inc"
#include "NvmIo.inc"
#include "IntelBlt.inc"
#include "PadHid.inc"
#include "HdaPcm.inc"
#include "WlanData.inc"
#include "NvmIdentify.inc"
#include "HdaRoute.inc"
#include "CorePark.inc"
#include "PadBus.inc"

/* Verify the I2C command, returned descriptor, input read and resulting
 * single confident contact as one operation through the real library. */
static int touch(void) {
    extern uint64_t ihAdmit(uint64_t, uint64_t) __asm__("fk_2_ihAdmit");
    extern uint64_t ihRequest(uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_4_ihRequest");
    extern uint64_t ihInput(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_5_ihInput");
    static _Alignas(8) uint8_t bus[4304];
    uint64_t p = (uintptr_t)bus;
    uint8_t desc[30] = {30,0,0,1,80,0,2,0,3,0,12,0,0,0,0,0,5,0,6,0};
    uint8_t input[12] = {12,0,7,7,0x23,0x01,0x56,0x04,9,0,1,1};
    uint64_t prefix = ihRequest(p+64,64,0x201,0);
    if (prefix != 2 || pbiReset(p,prefix,30,4) != 1 || pbiPump(p,0,0,0) != 1) return __LINE__;
    if (bus[144] != 1 || bus[148] != 2 || bus[153] != 5) return __LINE__;
    memcpy(bus+128,desc,14);
    if (pbiPump(p,4,0,14) != 1 || bus[205] != 3) return __LINE__;
    memcpy(bus+128,desc+14,16);
    if (pbiPump(p,516,0,16) != 2) return __LINE__;
    uint64_t n = ihAdmit(p+208,30);
    if (n != 12 || pbiReset(p,0,n,2) != 1 || pbiPump(p,0,0,0) != 1) return __LINE__;
    memcpy(bus+128,input,n);
    if (pbiPump(p,516,0,n) != 2 || ihInput(p+208,n,n,7,1) != UINT64_C(0x0456012300010103))
        return __LINE__;
    return 0;
}

static long invoke(long number, long a, long b, long c) {
    __asm__ volatile("syscall" : "+a"(number) : "D"(a), "S"(b), "d"(c) : "rcx", "r11", "cc", "memory");
    return number;
}

static int row(const char *key, unsigned code) {
    char line[64];
    size_t n = 0;
    while (*key) line[n++] = *key++;
    for (int i = 60; i >= 0; i -= 4) line[n++] = "0123456789abcdef"[((uint64_t)code >> i) & 15];
    line[n++] = '\n';
    return invoke(1,1,(long)line,n) != (long)n;
}

/* No CPU affinity, hardware instruction, control channel or block device. */
__attribute__((force_align_arg_pointer, noreturn)) void _start(void) {
    int failed = 0;
    failed |= row("IO CoreMap=", testCoreMap());
    failed |= row("IO NvmIo=", testNvmIo());
    failed |= row("IO IntelBlt=", testIntelBlt());
    failed |= row("IO PadHid=", testPadHid());
    failed |= row("IO HdaPcm=", testHdaPcm());
    failed |= row("IO WlanData=", testWlanData());
    failed |= row("IO NvmIdentify=", testNvmIdentify());
    failed |= row("IO HdaRoute=", testHdaRoute());
    failed |= row("IO CorePark=", testCorePark());
    failed |= row("IO PadBus=", testPadBus());
    failed |= row("IO touch=", touch());
    const char done[] = "FORM CONTROL DONE\n";
    if (!failed) failed = invoke(1,1,(long)done,sizeof(done)-1) != sizeof(done)-1;
    long delay[2] = {1,0};
    invoke(35,(long)delay,0,0);
    invoke(60,failed,0,0);
    __builtin_unreachable();
}
