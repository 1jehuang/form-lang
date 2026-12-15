import FormLang.Architecture.ServicePlatformReplaySwitch
import FormLang.Architecture.ServicePlatformReplayPaid
import FormLang.Architecture.ServicePlatformReplayJob

/-! Keep the cursor and replies of the same execution through settlement and DONE. -/
namespace FormLang.Architecture.ServicePlatformReplayTerminal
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

def initial (ram : Bytes) (scratch : St) (gf : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (f ip : Nat) : Option (XSt × Event × List ServiceDma.Reply) := do
  let (o,rs) ← ServicePlatformReplaySwitch.first ram scratch s last t ip
  let q ← ServicePlatformReplaySwitch.next false o scratch gf 80
  let out ← ServicePlatformReplaySwitch.next true q scratch gf 80
  let (op,n,m) ← ServicePlatformRejoinFetch.fetch out
  let (y,e) ← ServicePlatformReplayJob.finish out op n m gf f
  return (y,e,rs)

theorem initial_eq {base ram} (h : ServicePlatform.Handoff base ram) scratch gf s last t f :
    initial ram scratch gf s last t f 0x100049 =
      ServicePlatformVoluntaryDma.execute ram scratch gf s last t 80 80 f := by
  simp only [initial, ServicePlatformVoluntaryDma.execute, ServicePlatformReplaySwitch.first_eq h,
    ServicePlatformReplaySwitch.next_eq, ServicePlatformReplayJob.finish_eq]

def paid (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (f n g l ip : Nat) : Option End := do
  let (x,a,rs) ← initial ram scratch gf s last t f ip
  let one ← ServicePlatformReplayPaid.accept lsr false a.ram (ServicePlatformExitGate.handler x a) n
  let (y,e) ← ServicePlatformReplayJob.again (shareResetB one.x true).val scratch gf g
  let two ← ServicePlatformReplayPaid.accept (fun q => lsr (one.reads + q)) true e.ram
    (ServicePlatformFinalGate.handler y e) l
  return ⟨one,two,two.x,rs⟩

theorem paid_eq {base ram} (h : ServicePlatform.Handoff base ram) scratch gf lsr s last t f n g l :
    paid ram scratch gf lsr s last t f n g l 0x100049 =
      ServicePlatformPaidRun.run ram scratch gf lsr s last t f n g l := by
  simp only [paid, ServicePlatformPaidRun.run, initial_eq h, ServicePlatformReplayPaid.exact,
    reset_eq, ServicePlatformReplayJob.again_eq]

def terminal (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (f n g l i ip : Nat) : Option (S × List ServiceDma.Reply) := do
  let a ← paid ram scratch gf lsr s last t f n g l ip
  let v ← ServicePlatformDoneStop.attempt lsr i (ServicePlatformDoneLive.start a)
  return (v,a.replies)

theorem exact {base ram} (h : ServicePlatform.Handoff base ram) scratch gf lsr s last t f n g l i :
    terminal ram scratch gf lsr s last t f n g l i 0x100049 =
      ServicePlatformPaidTerminal.run ram scratch gf lsr s last t f n g l i := by
  simp only [terminal, ServicePlatformPaidTerminal.run, paid_eq h]

#print axioms initial_eq
#print axioms paid_eq
#print axioms exact
end FormLang.Architecture.ServicePlatformReplayTerminal
