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
#include "PadRequest.inc"
#include "PadMotion.inc"
#include "CoreWake.inc"
#include "IntelCopy.inc"
#include "IntelQueue.inc"
#include "WlanRx.inc"
#include "PadSession.inc"
#include "IntelBand.inc"
#include "CoreSuspend.inc"
#include "WlanDeliver.inc"
#include "Dmar.inc"
#include "Vtd.inc"
#include "PadContacts.inc"
#include "PadSynaptics.inc"
#include "PadConfirm.inc"
#include "WlanCard.inc"
#include "WlanContext.inc"
#include "WlanUcode.inc"
#include "WlanRfh.inc"
#include "WlanMld.inc"
#include "WlanBoot.inc"
#include "WlanPower.inc"
#include "WlanDma.inc"
#include "WlanKick.inc"
#include "WlanBind.inc"
#include "WlanCommand.inc"
#include "WlanPnvm.inc"
#include "WlanNotify.inc"
#include "WlanIrq.inc"
#include "WlanPhy.inc"
#include "WlanDispatch.inc"
#include "WlanNvm.inc"
#include "WlanStop.inc"
#include "WlanProbe.inc"
#include "WlanReset.inc"
#include "WlanDrain.inc"
#include "WlanClose.inc"
#include "WlanClock.inc"
#include "WlanPrph.inc"
#include "WlanCsr.inc"
#include "WlanPort.inc"
#include "WlanHeld.inc"
#include "WlanAck.inc"
#include "WlanFlush.inc"
#include "WlanOff.inc"
#include "WlanWake.inc"
#include "WlanSense.inc"
#include "VtdPort.inc"
#include "PadPort.inc"
#include "PadLink.inc"
#include "WlanDomain.inc"
#include "WlanUnit.inc"
#include "XgDrive.inc"
#include "XgDomain.inc"
#include "DualRoot.inc"
#include "DualUnit.inc"
#include "XgLease.inc"
#include "XgMediation.inc"
#include "WlanAntenna.inc"
#include "WlanRuntime.inc"
#include "CoreIdle.inc"
#include "SdwId.inc"
#include "XgRetire.inc"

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
    failed |= row("IO PadRequest=", testPadRequest());
    failed |= row("IO PadMotion=", testPadMotion());
    failed |= row("IO CoreWake=", testCoreWake());
    failed |= row("IO IntelCopy=", testIntelCopy());
    failed |= row("IO IntelQueue=", testIntelQueue());
    failed |= row("IO WlanRx=", testWlanRx());
    failed |= row("IO PadSession=", testPadSession());
    failed |= row("IO IntelBand=", testIntelBand());
    failed |= row("IO CoreSuspend=", testCoreSuspend());
    failed |= row("IO WlanDeliver=", testWlanDeliver());
    failed |= row("IO Dmar=", testDmar());
    failed |= row("IO Vtd=", testVtd());
    failed |= row("IO PadContacts=", testPadContacts());
    failed |= row("IO PadConfirm=", testPadConfirm());
    failed |= row("IO PadSynaptics=", testPadSynaptics());
    failed |= row("IO WlanCard=", testWlanCard());
    failed |= row("IO WlanContext=", testWlanContext());
    failed |= row("IO WlanUcode=", testWlanUcode());
    failed |= row("IO WlanRfh=", testWlanRfh());
    failed |= row("IO WlanMld=", testWlanMld());
    failed |= row("IO WlanBoot=", testWlanBoot());
    failed |= row("IO WlanPower=", testWlanPower());
    failed |= row("IO WlanDma=", testWlanDma());
    failed |= row("IO WlanKick=", testWlanKick());
    failed |= row("IO WlanBind=", testWlanBind());
    failed |= row("IO WlanCommand=", testWlanCommand());
    failed |= row("IO WlanPnvm=", testWlanPnvm());
    failed |= row("IO WlanNotify=", testWlanNotify());
    failed |= row("IO WlanIrq=", testWlanIrq());
    failed |= row("IO WlanPhy=", testWlanPhy());
    failed |= row("IO WlanDispatch=", testWlanDispatch());
    failed |= row("IO WlanNvm=", testWlanNvm());
    failed |= row("IO WlanStop=", testWlanStop());
    failed |= row("IO WlanProbe=", testWlanProbe());
    failed |= row("IO WlanReset=", testWlanReset());
    failed |= row("IO WlanDrain=", testWlanDrain());
    failed |= row("IO WlanClose=", testWlanClose());
    failed |= row("IO WlanClock=", testWlanClock());
    failed |= row("IO WlanPrph=", testWlanPrph());
    failed |= row("IO WlanCsr=", testWlanCsr());
    failed |= row("IO WlanPort=", testWlanPort());
    failed |= row("IO WlanHeld=", testWlanHeld());
    failed |= row("IO WlanAck=", testWlanAck());
    failed |= row("IO WlanFlush=", testWlanFlush());
    failed |= row("IO WlanOff=", testWlanOff());
    failed |= row("IO WlanWake=", testWlanWake());
    failed |= row("IO WlanSense=", testWlanSense());
    failed |= row("IO VtdPort=", testVtdPort());
    failed |= row("IO PadPort=", testPadPort());
    failed |= row("IO PadLink=", testPadLink());
    failed |= row("IO WlanDomain=", testWlanDomain());
    failed |= row("IO WlanUnit=", testWlanUnit());
    failed |= row("IO XgGrant=", testXgGrant());
    failed |= row("IO XgIdentify=", testXgIdentify());
    failed |= row("IO XgControl=", testXgControl());
    failed |= row("IO XgQueue=", testXgQueue());
    failed |= row("IO XgDrive=", testXgDrive());
    failed |= row("IO XgDomain=", testXgDomain());
    failed |= row("IO DualRoot=", testDualRoot());
    failed |= row("IO DualUnit=", testDualUnit());
    failed |= row("IO XgLeaseMap=", testXgLeaseMap());
    failed |= row("IO XgLease=", testXgLease());
    failed |= row("IO XgMediation=", testXgMediation());
    failed |= row("IO WlanAntenna=", testWlanAntenna());
    failed |= row("IO WlanRuntime=", testWlanRuntime());
    failed |= row("IO CoreIdle=", testCoreIdle());
    failed |= row("IO SdwId=", testSdwId());
    failed |= row("IO XgRetire=", testXgRetire());
    failed |= row("IO touch=", touch());
    finish(failed);
}
