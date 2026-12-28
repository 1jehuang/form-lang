/* Memory-only vectors for the same checked native image. The extra
 * entry point is used in the two guests; neither executes EFI services. */
#include "guest_vectors.h"
#include "HandoffMap.inc"
#include "HandoffVideo.inc"
#include "HandoffText.inc"
#include "PointerAxis.inc"
#include "ConsoleKey.inc"
#include "MousePacket.inc"
#include "LegacyGate.inc"
#include "PanelInk.inc"
#include "PanelNote.inc"
#include "PciRegion.inc"
#include "PciPolicy.inc"
#include "PciWindow.inc"
#include "NvmReset.inc"
#include "NvmStop.inc"
#include "HdaReset.inc"
#include "HdaLine.inc"
#include "HdaSamples.inc"

__attribute__((force_align_arg_pointer, noreturn)) void runVectors(void) {
    int failed = 0;
    failed |= row("NX HandoffMap=", testHandoffMap());
    failed |= row("NX HandoffVideo=", testHandoffVideo());
    failed |= row("NX HandoffText=", testHandoffText());
    failed |= row("NX PointerAxis=", testPointerAxis());
    failed |= row("NX ConsoleKey=", testConsoleKey());
    failed |= row("NX MousePacket=", testMousePacket());
    failed |= row("NX LegacyGate=", testLegacyGate());
    failed |= row("NX PanelInk=", testPanelInk());
    failed |= row("NX PanelNote=", testPanelNote());
    failed |= row("NX PciRegion=", testPciRegion());
    failed |= row("NX PciPolicy=", testPciPolicy());
    failed |= row("NX PciWindow=", testPciWindow());
    failed |= row("NX NvmReset=", testNvmReset());
    failed |= row("NX NvmStop=", testNvmStop());
    failed |= row("NX HdaReset=", testHdaReset());
    failed |= row("NX HdaLine=", testHdaLine());
    failed |= row("NX HdaSamples=", testHdaSamples());
    finish(failed);
}
