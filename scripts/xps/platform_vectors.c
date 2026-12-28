/* Independent test caller only. The platform algorithms and proofs are in
 * Form. Run this static init inside disposable guests, never on the host. */
#include "guest_vectors.h"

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
#include "PadReport.inc"
#include "HdaStream.inc"
#include "HdaRings.inc"
#include "WlanBuffer.inc"
#include "NvmAdmin.inc"
#include "NvmDoor.inc"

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
    failed |= row("IO PadReport=", testPadReport());
    failed |= row("IO HdaStream=", testHdaStream());
    failed |= row("IO HdaRings=", testHdaRings());
    failed |= row("IO WlanBuffer=", testWlanBuffer());
    failed |= row("IO NvmAdmin=", testNvmAdmin());
    failed |= row("IO NvmDoor=", testNvmDoor());
    failed |= row("IO touch=", touch());
    finish(failed);
}
