import FormLang.Architecture.ServicePlatformContinueOutcome
import FormLang.Architecture.ServicePlatformResultTrace

/-! Both live wrapper invocations on one admitted schedule and one device stream.
This endpoint is the saved PC for B's decoded INT, not its delivery. -/
namespace FormLang.Architecture.ServicePlatformResult
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformDma (Schedule Batch roots requests merge)
open ServicePlatformShim (Called)
open ServicePlatformInvoke (Pending)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformShimReturn (publish)
open ServicePlatformInitBytes (byte)
open ServicePlatformExitGate (Delivered)
open ServicePlatformExitTail (Done)
open ServicePlatformExitReset (output)
open ServicePlatformExitRun (event)
open ServicePlatformIntRun (Event)
open BootSerialReturn (Within S)
open ServicePlatformFirstResume (Output)
open ServicePlatformRejoinEntry (Returned)
open ServicePlatformContinuePaid renaming post → afterB
open ServicePlatformExitOutcome (subtotal)
open ServicePlatformContinueKeep (memory)
open ServicePlatformContinueCall (Entered)
open ServicePlatformInvokePost (postAt)

variable {initial ram m : Bytes} {x v z y yr zr : XSt} {B k n : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch u : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {a : Event} {row : S}
  {o q out : Output} {w : XSt} {e d : Event}

def run (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (f budget g : Nat) : Option (S × Output × Nat × XSt × Bytes × List ServiceDma.Reply) := do
  let (row,b,z,m,replies) ← ServicePlatformContinueOutcome.run ram scratch gf lsr s last t f budget
  let (ip,cpu,w) ← ServicePlatformInvoke.finish g z m
  return (row,b,ip,cpu,w,replies)

def Complete (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    (p : ServiceRun.Pair staged B lsr) (k : Nat) (s : Schedule) (last : Batch) (t : Tenant) :=
  let dev := ServiceDma.run (requests last s) ram
  ∃ o e w q d v, ∃ out : ServicePlatformFirstResume.Output, ∃ z y m row n yr zr b z₂ y₂ m₂,
    let a := event out.user (publish y) (afterStores m) gf
    ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
    Called ram x scratch gf retire p o e w q d v out z ∧ Pending p x v z y m ∧
    Delivered ram x v out.user (publish y) (afterStores m) gf a ∧
    Done p x v (publish y) a row n yr zr ∧ Entered p v zr a scratch b z₂ ∧
    ServicePlatformResultTrace.Pending p v zr a z₂ y₂ m₂ ∧
    Guest.Call.result .b (publish y₂) = Guest.Call.result .b (publish p.d.guest.z) ∧
    subtotal k n + 12 + 62 + 1 + 2 ≤ 12380 + BootSerialReturn.rowBound B ∧
    (∀ j, ¬ ServicePlatform.reserved j → postAt .b m₂ j = dev.1 j) ∧
    ∀ f budget g, run ram scratch gf lsr s last t f budget g =
      if f = 60 ∧ budget = n ∧ g = 62 then
        some (row,b,0x200044,publish y₂,postAt .b m₂,dev.2) else none

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (uart : Within B lsr)
    (s : Schedule) (last : Batch) (t : Tenant) (len : s.length = k+49) :
    Complete ram x scratch gf retire p k s last t := by
  obtain ⟨o,e,w,q,d,v,out,z,y,m,row,n,yr,zr,b,z₂,y₂,entry,c,r,g,done,called,pub,matched,time,ext,result⟩ :=
    ServicePlatformContinueOutcome.first h start uart s last t len
  obtain ⟨m₂,pending⟩ := ServicePlatformResultTrace.complete called pub
  refine ⟨o,e,w,q,d,v,out,z,y,m,row,n,yr,zr,b,z₂,y₂,m₂,entry,c,r,g,done,called,pending,
    matched,by omega,?_,?_⟩
  · intro j outside
    have span := outside
    unfold ServicePlatform.reserved at span
    have key : ServicePlatformResultKeep.Protected j := by
      unfold ServicePlatformResultKeep.Protected; omega
    exact (ServicePlatformResultStatus.off pending.trace.keeps j key).2.2.trans (ext j outside)
  · intro f budget fuel
    simp only [run,result,Option.bind_eq_bind]
    by_cases ok : f = 60 ∧ budget = n
    · obtain ⟨rfl,rfl⟩ := ok
      simp only [and_self,↓reduceIte,Option.bind_some,true_and]
      by_cases eq : fuel = 62
      · subst fuel; rw [pending.done]; rfl
      · have bad := mt (pending.fuel fuel).mp eq
        cases r : ServicePlatformInvoke.finish fuel z₂ (memory zr) with
        | none => simp [eq]
        | some => rw [r] at bad; exact False.elim (bad rfl)
    · have no : ¬ (f = 60 ∧ budget = n ∧ fuel = 62) := fun e => ok ⟨e.1,e.2.1⟩
      rw [ite_eq_right ok,ite_eq_right no]; rfl

/-- A wrong schedule length fails before the row or either publication can be returned. -/
theorem wrong_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) {s : Schedule} (len : s.length ≠ k+49)
    (last : Batch) (t : Tenant) (f budget g : Nat) :
    run ram scratch gf lsr s last t f budget g = none := by
  have bad : ServicePlatformExitDma.execute ram scratch gf s last t f = none := by
    cases eq : ServicePlatformExitDma.execute ram scratch gf s last t f with
    | none => rfl
    | some => exact False.elim (len (((ServicePlatformExitDma.exact_length h start s last t f).mp
        (by rw [eq]; rfl)).1))
  simp [run,ServicePlatformContinueOutcome.run,ServicePlatformContinue.run,
    ServicePlatformExitOutcome.run,bad]

private theorem budget_iff {α : Type} {r : Nat → Option α} {f n g : Nat} {v : α}
    (result : ∀ j, r j = if f = 60 ∧ j = n ∧ g = 62 then some v else none) :
    (∃ b, (r b).isSome ∧ ∀ j, (r j).isSome → j = b) ↔ f = 60 ∧ g = 62 := by
  simp only [result]
  constructor
  · rintro ⟨b,yes,_⟩
    split at yes
    · next eq => exact ⟨eq.1,eq.2.2⟩
    · contradiction
  · rintro ⟨rfl,rfl⟩
    refine ⟨n,by simp,?_⟩
    intro j yes
    by_cases eq : j = n
    · exact eq
    · simp [eq] at yes

/-- Only the correct schedule length and both exact body fuels can admit
an A row budget. The same unique budget is necessary for any success. -/
theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (uart : Within B lsr)
    (s : Schedule) (last : Batch) (t : Tenant) (f g : Nat) :
    (∃ b, (run ram scratch gf lsr s last t f b g).isSome ∧
      ∀ j, (run ram scratch gf lsr s last t f j g).isSome → j = b) ↔
      s.length = k+49 ∧ f = 60 ∧ g = 62 := by
  by_cases len : s.length = k+49
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,n,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,result⟩ := first h start uart s last t len
    rw [and_iff_right len]
    exact budget_iff (result := fun j => result f j g)
  · simp [wrong_length h start len,len]

/-- The pair, console and launch are chosen before the schedule or final
batch. No caller-supplied ledger, IRQ, guest or reset state is required. -/
theorem execute (h : ServicePlatform.Handoff initial ram) (ready : ServiceModeSwitch.Ready mode)
    (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook) (uart : Within B lsr) :
    ∃ (p : ServiceRun.Pair staged B lsr) (x : XSt) (k j : Nat),
      Started ram mode scratch gf retire p x k ∧ ServicePlatformConsole.Console p j ∧
      p.counted + 44 + (k+49) ≤ 23679 + 2 * BootSerialReturn.rowBound B ∧
      ∀ s last t, s.length = k+49 → Complete ram x scratch gf retire p k s last t := by
  obtain ⟨p,x,k,j,start,io⟩ := ServicePlatformConsole.execute h ready scratch gf retire uart
  exact ⟨p,x,k,j,start,io,ServicePlatformShimOutcome.bound start,first h start uart⟩

#print axioms first
#print axioms wrong_length
#print axioms exact_length
#print axioms execute
end FormLang.Architecture.ServicePlatformResult
