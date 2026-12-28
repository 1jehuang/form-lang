/* Exercise only memory procedures. No EFI call in either userspace guest. */
#include "guest_vectors.h"
#include "AcpiMap.inc"
#include "MpRoster.inc"
#include "FrameTile.inc"
#include "NvmPacket.inc"
#include "GptRead.inc"

__attribute__((force_align_arg_pointer, noreturn)) void runVectors(void) {
    int failed = 0;
    failed |= row("FW AcpiMap=", testAcpiMap());
    failed |= row("FW MpRoster=", testMpRoster());
    failed |= row("FW FrameTile=", testFrameTile());
    failed |= row("FW NvmPacket=", testNvmPacket());
    failed |= row("FW GptRead=", testGptRead());
    finish(failed);
}
