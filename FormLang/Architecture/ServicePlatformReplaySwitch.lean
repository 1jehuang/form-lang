import FormLang.Architecture.ServicePlatformReplayLaunch

/-! Share the exact CPU and byte views between the first three switches, including every failed cut. -/
namespace FormLang.Architecture.ServicePlatformReplaySwitch
open Backend.X64 BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S)
open ServicePlatformDma (Schedule Batch)
open ServicePlatformIntRun (Event)
open ServicePlatformFirstResume (Output)
open ServicePlatformFinalRun (End)
open ServicePlatformReplayCache (ranges bytes)
open ServicePlatformReplayWindows (shareDispatch dispatch_eq shareResetB reset_eq)

def first (ram : Bytes) (scratch : St) (s : Schedule) (last : Batch) (t : Tenant)
    (ip : Nat) : Option (Output × List ServiceDma.Reply) := do
  let (x,m,rs) ← ServicePlatformReplayLaunch.returned ram s last ip
  let o ← ServicePlatformFirstResume.run t (shareDispatch x true).val
    (ranges m [(0x102800,32)]).val scratch
  return (o,rs)

theorem first_eq {initial ram} (h : ServicePlatform.Handoff initial ram) (scratch : St)
    (s : Schedule) (last : Batch) (t : Tenant) :
    first ram scratch s last t 0x100049 = ServicePlatformDma.execute ram scratch s last t := by
  simp only [first, ServicePlatformDma.execute, ServicePlatformReplayLaunch.exact h, dispatch_eq, bytes]

def next (i : Bool) (o : Output) (scratch : St) (gf : Nat → Nat) (fuel : Nat) : Option Output := do
  let e ← ServicePlatformIntRun.runAt i o gf
  let v ← ServicePlatformVoluntary.accept i o
    { e with ram := (ranges e.ram [(0x100223,0x1ea)]).val } fuel
  ServicePlatformPeerResume.runAt (!i) (shareDispatch v true).val scratch

theorem next_eq i o scratch gf fuel :
    next i o scratch gf fuel = ServicePlatformVoluntary.next i o scratch gf fuel := by
  simp only [next, ServicePlatformVoluntary.next, dispatch_eq, bytes]

#print axioms first_eq
#print axioms next_eq
end FormLang.Architecture.ServicePlatformReplaySwitch
