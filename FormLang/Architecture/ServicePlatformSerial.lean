import FormLang.Architecture.ServicePlatformSerialSafety
import FormLang.Architecture.ServicePlatformSerialLate
import FormLang.Architecture.ServicePlatformSerialPlan

/-! Finite UART completeness of the projected paired image. The offline
planner checks a bounded prefix. It is not a timeout in the assembly.
The machine itself can spin forever without a ready UART. -/
namespace FormLang.Architecture.ServicePlatformSerial
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Backend.X64StagedRun (wire)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within Uart)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformRun (Started)
open ServicePlatformFinalRun (End)
open ServicePlatformFinal (Complete total)
open ServicePlatformDoneLive (start Off)
open ServicePlatformDoneStep (Path step)
open ServicePortLog (writes)
open ServicePlatformTerminalRun (run)
open ServicePlatformSerialBudget (Costs)
open ServicePlatformTerminalReply (release)
open ServicePlatformTerminal (Finished Kept)
open ServicePlatformQueue (cursor)
open ServicePlatformSerialCount (hits)
open ServicePlatformSerialPlan (plan)

variable {initial ram : Bytes} {x : XSt} {B k j : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {s : Schedule} {last : Batch} {t : Tenant} {r : End}
variable {b : ByteArray} {regs : Sys.KAdmission.Mem} {u : S} {rs : List ServiceDma.Reply}
  {f n g l i : Nat}

/-- All matching DMA schedules and either initial root admit these same
prices. Only successful polls are used in the proof, never future readiness. -/
theorem realize (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram b regs x k)
    (len : s.length = k+49) (costs : Costs lsr j n l i) (scratch : St) (gf : Nat → Nat)
    (last : Batch) (t : Tenant) : ∃ u, run ram scratch gf lsr s last t 60 n 62 l i =
      some (u,(ServiceDma.run (requests last s) ram).2) ∧ u.reads = j := by
  obtain ⟨B,cur⟩ := ServicePlatformSerialBudget.cursor_eq costs
  obtain ⟨good,w,same,_⟩ := ServicePlatformSerialExtend.extend cur
  obtain ⟨p,y,q,a,st,_,all⟩ := ServicePlatformTerminal.execute h ServiceModeSwitch.witness
    scratch gf ServiceResume.silent w
  have eq := (st.launch ram gf).unique launch
  obtain ⟨r,u,d⟩ := all s last t (by rw [len,eq.2])
  have moved : Costs good j n l i := ServicePlatformSerialCosts.move costs
    (fun z lt => by rw [same z lt])
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ServicePlatformSerialBudget.unique
    (ServicePlatformSerialBudget.actual d.prior) moved
  have ok := d.exact 60 p.a.m 62 p.d.m (ServicePlatformDone.fuel p a)
  rw [ite_eq_left (And.intro rfl ⟨rfl,rfl,rfl,rfl⟩),d.prior.replies] at ok
  exact ⟨u,ServicePlatformSerialTransfer.complete ok (fun z lt =>
    (same z (show z < a by rw [← d.out.reads]; exact lt)).symm),d.out.reads⟩

/-- The actual executable accepts exactly the specified schedule and
instruction counts, even when the status stream has only finite progress. -/
theorem exact (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram b regs x k) :
    (run ram scratch gf lsr s last t f n g l i).isSome ↔
      s.length = k+49 ∧ f = 60 ∧ g = 62 ∧ ∃ j, Costs lsr j n l i := by
  constructor
  · intro ok
    obtain ⟨⟨u,rs⟩,eq⟩ := Option.isSome_iff_exists.mp ok
    have v := ServicePlatformSerialSafety.safe h launch eq
    exact ⟨v.length,v.guests.1,v.guests.2,u.reads,v.costs⟩
  · rintro ⟨len,rfl,rfl,j,cost⟩
    obtain ⟨u,ok,_⟩ := realize h launch len cost scratch gf last t
    rw [ok]; rfl

theorem planned (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram b regs x k)
    (len : s.length = k+49) {limit : Nat} :
    plan lsr limit = some (j,n,l,i) ↔ j ≤ limit ∧ ∃ u,
      run ram scratch gf lsr s last t 60 n 62 l i = some (u,(ServiceDma.run (requests last s) ram).2) ∧
      u.reads = j := by
  rw [ServicePlatformSerialPlan.plan_eq]
  constructor
  · rintro ⟨cost,le⟩; exact ⟨le,realize h launch len cost scratch gf last t⟩
  · rintro ⟨le,u,ok,rfl⟩; exact ⟨(ServicePlatformSerialSafety.safe h launch ok).costs,le⟩

/-- Completion within a status-read budget, not a physical deadline. -/
def AcceptedBy (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (limit : Nat) : Prop :=
  ∃ f n g l i u rs, run ram scratch gf lsr s last t f n g l i = some (u,rs) ∧ u.reads ≤ limit

theorem threshold (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram b regs x k)
    (limit : Nat) : AcceptedBy ram scratch gf lsr s last t limit ↔
      s.length = k+49 ∧ 119 ≤ hits lsr limit := by
  have reach := ServicePlatformSerialCount.completes lsr limit wire
  rw [show wire.length = 119 from Receipt.wire_length _ _] at reach
  rw [← reach]
  constructor
  · rintro ⟨f,n,g,l,i,u,rs,ok,le⟩
    have d := ServicePlatformSerialSafety.safe h launch ok
    obtain ⟨B,c⟩ := ServicePlatformSerialBudget.cursor_eq d.costs
    exact ⟨d.length,B,u.reads,le,c⟩
  · rintro ⟨len,B,j,le,c⟩
    obtain ⟨n,l,i,cost⟩ := ServicePlatformSerialCosts.available c
    obtain ⟨u,ok,rfl⟩ := realize h launch len cost scratch gf last t
    exact ⟨60,n,62,l,i,u,_,ok,le⟩

/-- Choose one launch, not a fresh machine for each status trace or schedule. -/
theorem execute (h : ServicePlatform.Handoff initial ram) :
    ∃ x k, (∀ pad regs, ServicePlatformLaunch.Run ram (ServicePlatformSnapshot.image ram pad) regs x k) ∧
      k ≤ 829 ∧ ∀ scratch gf lsr s last t limit,
        AcceptedBy ram scratch gf lsr s last t limit ↔ s.length = k+49 ∧ 119 ≤ hits lsr limit := by
  obtain ⟨x,k,launch⟩ := ServicePlatformLaunch.uniform h
  exact ⟨x,k,launch,(launch ram id).bound,fun _ gf _ _ _ _ => threshold h (launch ram gf)⟩

#print axioms realize
#print axioms exact
#print axioms planned
#print axioms threshold
#print axioms execute
end FormLang.Architecture.ServicePlatformSerial
