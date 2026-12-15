import FormLang.Architecture.ServicePlatformSwitchExact
import FormLang.Architecture.ServicePlatformSwitchReturn

namespace FormLang.Architecture.ServicePlatformSwitchBudget
open Backend.X64 BootByteWalk
open ServicePlatformFirstSwitch ServicePlatformFirstSplit
open ServicePlatformFirstWrites (put)
open ServicePlatformSwitchStep (window)

theorem gate (x : XSt) (m : Bytes) (k : Nat) :
    window 0x10011b 0x100337 k PairedImage.firstJob x m =
      if k = 2 then some (select x 0x109000,m) else none :=
  ServicePlatformSwitchExact.exact (ServicePlatformSwitchStep.gate x m) k

theorem publish (x : XSt) (m : Bytes) (k : Nat) :
    let b := put m 0x101128 (x.r 0)
    window 0x100337 0x100346 k before x m =
      if k = 3 then some (switch x (word b (x.r 0+8)),b) else none :=
  ServicePlatformSwitchExact.exact (ServicePlatformSwitchStep.publish x m) k

theorem arm (x : XSt) (m : Bytes) (k : Nat) :
    let y := stack x 16384
    window 0x100346 0x10035c k after x m =
      if k = 3 then some (lower y 176,put m 0x1010c4 (y.r RSP)) else none :=
  ServicePlatformSwitchExact.exact (ServicePlatformSwitchStep.arm x m) k

theorem restore (x : XSt) (job : Bool) (scratch u : Sys.X86Trap.St) (k : Nat) :
    ServicePlatformSwitchReturn.run PairedImage.restoreBytes
      (ServicePlatformSwitchRegs.live x (BootRestore.view x job scratch)) k = some u ↔
    k = 22 ∧ BootRestore.executeCode PairedImage.restoreBytes (BootRestore.view x job scratch) = some u := by
  rw [ServicePlatformSwitchReturn.exact, ServicePlatformSwitchRegs.dead]

#print axioms gate
#print axioms publish
#print axioms arm
#print axioms restore
end FormLang.Architecture.ServicePlatformSwitchBudget
