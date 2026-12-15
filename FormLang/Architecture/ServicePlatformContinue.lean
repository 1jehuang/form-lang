import FormLang.Architecture.ServicePlatformContinueEntry

/-! B resumes on the physical projection of A's selected machine. The
same schedule and polling stream determine all prior witnesses. In
particular, a failed row cannot proceed by borrowing a fresh B frame. -/
namespace FormLang.Architecture.ServicePlatformContinue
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
open ServicePlatformContinueEntry (Resumed)
open ServicePlatformExitOutcome (subtotal)

variable {initial ram m : Bytes} {x v z y yr zr : XSt} {B k n : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch u : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {a : Event} {row : S}
  {o q out : Output} {w : XSt} {e d : Event}

def run (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (fuel budget : Nat) :
    Option (S × Output × (Guest.Shim.Op × Nat × Bytes) × List ServiceDma.Reply) := do
  let (receipt,selected,replies) ← ServicePlatformExitOutcome.run ram scratch gf lsr s last t fuel budget
  let b ← ServicePlatformPeerResume.runAt true selected scratch
  let next ← ServicePlatformRejoinFetch.fetch b
  return (receipt,b,next,replies)

def Complete (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    (p : ServiceRun.Pair staged B lsr) (k : Nat) (s : Schedule) (last : Batch) (t : Tenant) :=
  let dev := ServiceDma.run (requests last s) ram
  ∃ o e w q d v, ∃ out : ServicePlatformFirstResume.Output, ∃ z y m row n yr zr b,
    let a := event out.user (publish y) (afterStores m) gf
    ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
    Called ram x scratch gf retire p o e w q d v out z ∧ Pending p x v z y m ∧
    Delivered ram x v out.user (publish y) (afterStores m) gf a ∧
    Done p x v (publish y) a row n yr zr ∧ Resumed p v zr a scratch b ∧
    subtotal k n ≤ 12303 + BootSerialReturn.rowBound B ∧
    (∀ j, ¬ ServicePlatform.reserved j → afterB (byte (output zr)) j = dev.1 j) ∧
    ∀ f budget, run ram scratch gf lsr s last t f budget =
      if f = 60 ∧ budget = n then some (row,b,(.load 7 0,4,afterB (byte (output zr))),dev.2) else none

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (uart : Within B lsr)
    (s : Schedule) (last : Batch) (t : Tenant) (len : s.length = k+49) :
    Complete ram x scratch gf retire p k s last t := by
  obtain ⟨o,e,w,q,d,v,out,z,y,m,row,n,yr,zr,entry,c,r,g,done,time,ext,result⟩ :=
    ServicePlatformExitOutcome.first h start uart s last t len
  obtain ⟨b,res⟩ := ServicePlatformContinueEntry.resume h c r g done
  refine ⟨o,e,w,q,d,v,out,z,y,m,row,n,yr,zr,b,entry,c,r,g,done,res,time,?_,?_⟩
  · intro j outside
    have span := outside
    unfold ServicePlatform.reserved at span
    exact (res.exterior j outside).trans ((ServicePlatformExitFrame.off g done j (by omega)
      (by omega) (by omega)).symm.trans (ext j outside))
  · intro f budget
    simp only [run,result,Option.bind_eq_bind]
    split
    · simp only [Option.bind_some,res.returned.execute,res.fetch]; rfl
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
    | none => simp [run,ServicePlatformExitOutcome.run,eq] at yes
    | some => rfl
  · rintro ⟨len,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,n,_,_,_,_,_,_,_,_,_,_,_,result⟩ := first h start uart s last t len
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


open ServicePlatformDma in
/-- The example DMA byte survives the switch, B's actual entry and all
four translated reads. Neither the A request nor A's stack is refilled. -/
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k n : Nat) (row : S) (b : Output) (m : Bytes),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      subtotal k n ≤ 13221 ∧
      run ram scratch gf (fun _ => 0x20) (Example.busy (k+48)) Example.last .b 60 n =
        some (row,b,(.load 7 0,4,m),Example.transcript (k+48)) ∧
      ServicePortLog.writes row.log = Receipt.line 0x201000 1 42 ∧ row.reads = 52 ∧
      (∀ j, Sys.KBootPages.privateByte .a j → m j = 0) ∧
      b.user.rip = 0x200002 ∧ b.cpu.m.cr3 = 0x10d000 ∧ m 0x800000 = 0xa5 := by
  let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
  have h : ServicePlatform.Handoff initial ram := ⟨Example.pre,rfl⟩
  obtain ⟨zero,p,x,k,_,start,_⟩ := ServicePlatformDma.witness initial scratch gf
  obtain ⟨_,_,_,_,_,_,_,_,_,_,row,n,_,zr,b,_,_,_,_,done,res,time,ext,result⟩ :=
    first h start BootSerialReturn.within_ready (Example.busy (k+48)) Example.last .b (by simp [Example.busy])
  obtain ⟨value,replies⟩ := Example.observed ram (k+48)
  refine ⟨zero,p,x,k,n,row,b,afterB (byte (output zr)),start,time,?_,done.receipt,?_,
    res.wiped,res.returned.pc,res.returned.switched.root,?_⟩
  · rw [result,ite_eq_left (And.intro rfl rfl),replies]
  · exact Nat.le_antisymm done.reads.2 done.reads.1
  · exact (ext _ (by unfold ServicePlatform.reserved; decide)).trans value

#print axioms execute
#print axioms exact_length
#print axioms witness
#print axioms first
end FormLang.Architecture.ServicePlatformContinue
