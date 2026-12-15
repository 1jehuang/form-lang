import FormLang.Architecture.ServicePlatformPaidRun
import FormLang.Architecture.ServicePlatformReplayCache

namespace FormLang.Architecture.ServicePlatformReplayJob
open Backend.X64 BootByteWalk
open Sys.X86Trap (St)
open ServicePlatformIntRun (Event)
open ServicePlatformFirstResume (Output)
open ServicePlatformReplayCache (ranges)

-- Rebuild each byte view after the shim so invocation sees its writes.
private def windowsA : List (Nat × Nat) :=
  [(0x200000,464),(0x107000,32),(0x108fc0,64),(0x103000,8),(0x104000,8),(0x105000,16),(0x106000,40)]

private def windowsB : List (Nat × Nat) :=
  [(0x200000,464),(0x111000,24),(0x112fc0,64),(0x10d000,8),(0x10e000,8),(0x10f000,16),(0x110000,40)]

def finish (out : Output) (op : Guest.Shim.Op) (n : Nat) (b : Bytes) (gf : Nat → Nat)
    (fuel : Nat) : Option (XSt × Event) := do
  let (z,w) ← ServicePlatformShimStep.finish out op n (ranges b windowsA).val
  let (ip,s,m) ← ServicePlatformInvoke.finish fuel z (ranges w windowsA).val
  let e ← ServicePlatformExitRun.deliver out.user s ip m gf
  return (s,e)

theorem finish_eq (out : Output) (op : Guest.Shim.Op) (n : Nat) (b : Bytes) (gf : Nat → Nat)
    (fuel : Nat) :
    finish out op n b gf fuel = ServicePlatformExitRun.finish out op n b gf fuel := by
  simp only [finish, ServicePlatformReplayCache.bytes, ServicePlatformExitRun.finish]

def again (cpu : XSt) (scratch : St) (gf : Nat → Nat) (fuel : Nat) : Option (XSt × Event) := do
  let b ← ServicePlatformPeerResume.runAt true cpu scratch
  let (op,n,m) ← ServicePlatformRejoinFetch.fetch b
  let (z,bytes) ← ServicePlatformShimStep.finishJob .b b op n (ranges m windowsB).val
  let (ip,user,w) ← ServicePlatformInvoke.finish fuel z (ranges bytes windowsB).val
  let irq ← ServicePlatformExitRun.deliverAt true b.user user ip w gf
  return (user,irq)

theorem again_eq (cpu : XSt) (scratch : St) (gf : Nat → Nat) (fuel : Nat) :
    again cpu scratch gf fuel = ServicePlatformPaidRun.again cpu scratch gf fuel := by
  simp only [again, ServicePlatformReplayCache.bytes, ServicePlatformPaidRun.again]

#print axioms finish_eq
#print axioms again_eq
end FormLang.Architecture.ServicePlatformReplayJob
