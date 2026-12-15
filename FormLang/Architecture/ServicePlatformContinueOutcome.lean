import FormLang.Architecture.ServicePlatformContinue
import FormLang.Architecture.ServicePlatformContinueReturn

/-! B's wrapper entry is derived from the same schedule, interrupt frames
and A console row. The executable path stops at B's CALL. The following
warm projection proves publication and pricing, not delivery of B's exit. -/
namespace FormLang.Architecture.ServicePlatformContinueOutcome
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
open ServicePlatformContinueReturn (Outcome)

variable {initial ram m : Bytes} {x v z y yr zr : XSt} {B k n : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch u : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {a : Event} {row : S}
  {o q out : Output} {w : XSt} {e d : Event}

def run (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (fuel budget : Nat) : Option (S × Output × XSt × Bytes × List ServiceDma.Reply) := do
  let (row,b,(op,n,m),replies) ← ServicePlatformContinue.run ram scratch gf lsr s last t fuel budget
  let (guest,bytes) ← ServicePlatformShimStep.finishJob .b b op n m
  return (row,b,guest,bytes,replies)

def Complete (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    (p : ServiceRun.Pair staged B lsr) (k : Nat) (s : Schedule) (last : Batch) (t : Tenant) :=
  let dev := ServiceDma.run (requests last s) ram
  ∃ o e w q d v, ∃ out : ServicePlatformFirstResume.Output, ∃ z y m row n yr zr b z₂ y₂,
    let a := event out.user (publish y) (afterStores m) gf
    ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
    Called ram x scratch gf retire p o e w q d v out z ∧ Pending p x v z y m ∧
    Delivered ram x v out.user (publish y) (afterStores m) gf a ∧
    Done p x v (publish y) a row n yr zr ∧ Entered p v zr a scratch b z₂ ∧
    Outcome zr z₂ y₂ ∧ Guest.Call.result .b (publish y₂) = Guest.Call.result .b (publish p.d.guest.z) ∧
    subtotal k n ≤ 12303 + BootSerialReturn.rowBound B ∧
    (∀ j, ¬ ServicePlatform.reserved j → memory zr j = dev.1 j) ∧
    ∀ f budget, run ram scratch gf lsr s last t f budget =
      if f = 60 ∧ budget = n then some (row,b,z₂,memory zr,dev.2) else none

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (uart : Within B lsr)
    (s : Schedule) (last : Batch) (t : Tenant) (len : s.length = k+49) :
    Complete ram x scratch gf retire p k s last t := by
  obtain ⟨o,e,w,q,d,v,out,z,y,m,row,n,yr,zr,b,entry,c,r,g,done,res,time,ext,result⟩ :=
    ServicePlatformContinue.first h start uart s last t len
  obtain ⟨z₂,called,ran⟩ := ServicePlatformContinueCall.call res
  obtain ⟨y₂,pub⟩ := ServicePlatformContinueReturn.finish called
  refine ⟨o,e,w,q,d,v,out,z,y,m,row,n,yr,zr,b,z₂,y₂,entry,c,r,g,done,called,pub,
    (ServicePlatformContinueReturn.matched p pub).2.2.1,time,?_,?_⟩
  · intro j outside
    have span := outside
    unfold ServicePlatform.reserved at span
    exact (ServicePlatformShimFrame.off_at .b _ j (by change j < 0x10d000 ∨ 0x111000 ≤ j; omega)
      (by change j < 0x112ff8 ∨ 0x113000 ≤ j; omega)).trans (ext j outside)
  · intro f budget
    simp only [run,result,Option.bind_eq_bind]
    split
    · simp only [Option.bind_some,ran]; rfl
    · rfl

/-- An accepted execution cannot use an incorrect launch schedule or
pre-RET budget. For a valid schedule there is exactly one row budget. -/
theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (uart : Within B lsr)
    (s : Schedule) (last : Batch) (t : Tenant) (f : Nat) :
    (∃ b, (run ram scratch gf lsr s last t f b).isSome ∧
      ∀ j, (run ram scratch gf lsr s last t f j).isSome → j = b) ↔
      s.length = k+49 ∧ f = 60 := by
  constructor
  · rintro ⟨b,yes,_⟩
    apply (ServicePlatformExitDma.exact_length h start s last t f).mp
    cases eq : ServicePlatformExitDma.execute ram scratch gf s last t f with
    | none => simp [run,ServicePlatformContinue.run,ServicePlatformExitOutcome.run,eq] at yes
    | some => rfl
  · rintro ⟨len,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,n,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,result⟩ := first h start uart s last t len
    refine ⟨n,by simp [result],?_⟩
    intro b ok
    by_cases eq : b = n
    · exact eq
    · simp [result,eq] at ok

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
#print axioms exact_length
#print axioms execute
end FormLang.Architecture.ServicePlatformContinueOutcome
