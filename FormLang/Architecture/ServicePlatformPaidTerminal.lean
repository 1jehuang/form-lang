import FormLang.Architecture.ServicePlatformPaidPrice
import FormLang.Architecture.ServicePlatformPaidTransfer
import FormLang.Architecture.ServicePlatformSerialExtend

/-! A single paired execution up to OUT. Finite successful traces depend only on
    consumed status words, even if the oracle then stalls forever. -/
namespace FormLang.Architecture.ServicePlatformPaidTerminal
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformIntRun (Event)
open ServicePlatformExitReset (output)
open ServicePlatformFirstResume (Output)
open ServicePlatformFinalRun (End)
open ServicePlatformShimReturn (publish)
open ServicePlatformInvokePost (postAt)
open ServicePlatformExitRun (event eventAt)
open ServicePlatformExitGate (Delivered)
open ServicePlatformContinueCall (Entered)
open ServicePlatformFinalGate (Gate)
open ServicePlatformSettleDispatch (Sent dest count)
open ServicePlatformSettleStep (atPC)
open ServicePlatformFrontStep (start)
open ServicePlatformRun (Started)
open ServicePlatformShim (Called)
open ServicePlatformInvoke (Pending)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformSelected (Selected)

variable {initial ram : Bytes} {x : XSt} {B k j : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr}

open ServicePlatformPaid (Complete)
open ServicePlatformDone (fuel)
variable {s : Schedule} {last : Batch} {t : Tenant} {r : End}
  {pad : ByteArray} {regs : Sys.KAdmission.Mem} {u : S} {rs : List ServiceDma.Reply}
  {f n g l i : Nat}

/-- The dispatcher charges include the scans and native quota decisions. -/
def run (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (f n g l i : Nat) (ip : Nat := 0x100049) : Option (S × List ServiceDma.Reply) := do
  let a ← ServicePlatformPaidRun.run ram scratch gf lsr s last t f n g l ip
  let v ← ServicePlatformDoneStop.attempt lsr i (ServicePlatformDoneLive.start a)
  return (v,a.replies)

theorem transfer (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs))
    {other : Nat → Nat} (agree : ∀ q, q < u.reads → other q = lsr q) :
    run ram scratch gf other s last t f n g l i = some (u,rs) := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok ⊢
  obtain ⟨e,prior,v,lastStep,rfl,rfl⟩ := ok
  obtain ⟨pre,pc,event⟩ := ServicePlatformSerialSuffix.sound lastStep
  obtain ⟨prior',pre'⟩ := ServicePlatformPaidTransfer.cut prior pre agree
  refine ⟨e,prior',v,?_,rfl,rfl⟩
  simp [ServicePlatformDoneStop.attempt,pre'.exec,guard,pc,event]

theorem exact (c : Complete ram x scratch gf retire p j s last t regs n l r u)
    (f a g b i : Nat) :
    run ram scratch gf lsr s last t f a g b i =
      if f = 60 ∧ a = n ∧ g = 62 ∧ b = l ∧ i = fuel p j then some (u,r.replies) else none := by
  rw [run,c.exact]
  by_cases prior : f = 60 ∧ a = n ∧ g = 62 ∧ b = l
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := prior
    simp only [and_self,↓reduceIte,true_and,Option.bind_eq_bind,Option.bind_some,c.report.exact]
    split <;> rfl
  · rw [ite_eq_right prior,ite_eq_right (fun ok => prior ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1⟩)]
    rfl

theorem execute (h : ServicePlatform.Handoff initial ram) (ready : ServiceModeSwitch.Ready mode)
    (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook) (uart : Within B lsr) :
    ∃ (p : ServiceRun.Pair staged B lsr) (x : XSt) (k j : Nat),
      Started ram mode scratch gf retire p x k ∧ ServicePlatformConsole.Console p j ∧
      ∀ s last t, s.length = k+49 → ∀ regs, ∃ r u,
        Complete ram x scratch gf retire p j s last t regs (12627+p.a.m) (12627+p.d.m) r u := by
  obtain ⟨p,x,k,j,st,io⟩ := ServicePlatformConsole.execute h ready scratch gf retire uart
  refine ⟨p,x,k,j,st,io,?_⟩
  intro s last t len regs
  obtain ⟨n,l,r,u,c⟩ := ServicePlatformPaid.first h st uart io s last t len regs
  obtain ⟨rfl,rfl⟩ := ServicePlatformPaidPrice.charges c
  exact ⟨r,u,c⟩

theorem of_run (h : ServicePlatform.Handoff initial ram) (ready : ServiceModeSwitch.Ready mode)
    (retire : BootInterrupt.Hook) (uart : Within B lsr)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) (regs : Sys.KAdmission.Mem) :
    ∃ (p : ServiceRun.Pair staged B lsr) (x : XSt) (k j : Nat) (r : End),
      Started ram mode scratch gf retire p x k ∧ ServicePlatformConsole.Console p j ∧
      Complete ram x scratch gf retire p j s last t regs n l r u ∧
      rs = r.replies ∧ s.length = k+49 ∧ f = 60 ∧ n = 12627+p.a.m ∧ g = 62 ∧
      l = 12627+p.d.m ∧ i = fuel p j := by
  obtain ⟨p,x,k,j,st,io,all⟩ := execute h ready scratch gf retire uart
  have len : s.length = k+49 := by
    apply Classical.byContradiction
    intro bad
    rw [run,ServicePlatformPaidExact.wrong_length h st bad] at ok
    contradiction
  obtain ⟨r,v,c⟩ := all s last t len regs
  rw [exact c] at ok
  split at ok
  · next checks =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := checks
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact ⟨p,x,k,j,r,st,io,c,rfl,len,rfl,rfl,rfl,rfl,rfl⟩
  · contradiction

theorem recover (h : ServicePlatform.Handoff initial ram) (ready : ServiceModeSwitch.Ready mode)
    (retire : BootInterrupt.Hook) (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs))
    (regs : Sys.KAdmission.Mem) :
    ∃ good, (∀ q, q < u.reads → good q = lsr q) ∧ Within (u.reads+1) good ∧
      ∃ (p : ServiceRun.Pair staged (u.reads+1) good) (x : XSt) (k : Nat) (r : End),
        Started ram mode scratch gf retire p x k ∧ ServicePlatformConsole.Console p u.reads ∧
        Complete ram x scratch gf retire p u.reads s last t regs n l r u ∧
        rs = r.replies ∧ s.length = k+49 ∧ f = 60 ∧ n = 12627+p.a.m ∧ g = 62 ∧
        l = 12627+p.d.m ∧ i = fuel p u.reads := by
  obtain ⟨good,w,same⟩ := ServicePlatformSerialExtend.bound lsr u.reads
  obtain ⟨p,x,k,j,r,st,io,c,e,checks⟩ := of_run h ready retire w (transfer ok same) regs
  have eq := c.report.reads
  subst j
  exact ⟨good,same,w,p,x,k,r,st,io,c,e,checks⟩

#print axioms run
#print axioms transfer
#print axioms exact
#print axioms execute
#print axioms of_run
#print axioms recover
end FormLang.Architecture.ServicePlatformPaidTerminal
