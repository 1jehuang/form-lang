import FormLang.Architecture.ServicePlatformPaidRealize
import FormLang.Architecture.ServicePlatformPaidSafety
import FormLang.Architecture.ServicePlatformSerialPlan
import FormLang.Architecture.ServicePlatformSerialCount

/-! Exact admission and finite read limits for both paid handlers through OUT. -/
namespace FormLang.Architecture.ServicePlatformPaidSerial
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Backend.X64StagedRun (wire)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformFinalRun (End)
open ServicePlatformPaidTerminal (run)
open ServicePlatformSerialBudget (Costs)
open ServicePlatformIntQuota (view)
open ServicePlatformTerminalReply (release)
open ServicePortLog (writes)

variable {initial ram : Bytes} {x : XSt} {k j : Nat} {lsr gf : Nat → Nat} {scratch : St}
variable {s : Schedule} {last : Batch} {t : Tenant} {r : End}
  {pad : ByteArray} {regs : Sys.KAdmission.Mem} {u : S} {rs : List ServiceDma.Reply}
  {f n g l i : Nat}

open ServicePlatformPaidSafety (safe Budget)
open ServicePlatformPaidRealize (realize)
open ServicePlatformSerialCount (hits)

/-- Reuse the finite poll planner. Only the fixed handler work is new. -/
def plan (lsr : Nat → Nat) (limit : Nat) : Option (Nat × Nat × Nat × Nat) :=
  (ServicePlatformSerialPlan.plan lsr limit).map fun (j,a,b,i) => (j,12627+a,12627+b,i)

theorem plan_eq {limit : Nat} :
    plan lsr limit = some (j,n,l,i) ↔ Budget lsr j n l i ∧ j ≤ limit := by
  constructor
  · intro ok
    obtain ⟨⟨j',a,b,i'⟩,eq,hit⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (show j' = j ∧ 12627+a = n ∧ 12627+b = l ∧ i' = i by
      simpa only [Prod.mk.injEq] using hit)
    obtain ⟨cost,le⟩ := ServicePlatformSerialPlan.plan_eq.mp eq
    exact ⟨⟨a,b,cost,rfl,rfl⟩,le⟩
  · rintro ⟨⟨a,b,cost,rfl,rfl⟩,le⟩
    rw [plan,ServicePlatformSerialPlan.plan_eq.mpr ⟨cost,le⟩]
    rfl

theorem exact (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram pad regs x k) :
    (run ram scratch gf lsr s last t f n g l i).isSome ↔
      s.length = k+49 ∧ f = 60 ∧ g = 62 ∧ ∃ j, Budget lsr j n l i := by
  constructor
  · intro ok
    obtain ⟨⟨u,rs⟩,eq⟩ := Option.isSome_iff_exists.mp ok
    have d := safe h launch eq
    exact ⟨d.length,d.guests.1,d.guests.2,u.reads,d.budget⟩
  · rintro ⟨len,rfl,rfl,j,_,_,cost,rfl,rfl⟩
    obtain ⟨u,ok,_⟩ := realize h launch len cost scratch gf last t
    rw [ok]; rfl

theorem planned (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram pad regs x k)
    (len : s.length = k+49) {limit : Nat} :
    plan lsr limit = some (j,n,l,i) ↔ j ≤ limit ∧ ∃ u,
      run ram scratch gf lsr s last t 60 n 62 l i = some (u,(ServiceDma.run (requests last s) ram).2) ∧
      u.reads = j := by
  rw [plan_eq]
  constructor
  · rintro ⟨⟨a,b,cost,rfl,rfl⟩,le⟩; exact ⟨le,realize h launch len cost scratch gf last t⟩
  · rintro ⟨le,u,ok,rfl⟩; exact ⟨(safe h launch ok).budget,le⟩

/-- Finish with at most this many status reads. This is not a wall-clock deadline. -/
def AcceptedBy (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (limit : Nat) : Prop :=
  ∃ f n g l i u rs, run ram scratch gf lsr s last t f n g l i = some (u,rs) ∧ u.reads ≤ limit

theorem threshold (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram pad regs x k)
    (limit : Nat) : AcceptedBy ram scratch gf lsr s last t limit ↔
      s.length = k+49 ∧ 119 ≤ hits lsr limit := by
  have reach := ServicePlatformSerialCount.completes lsr limit wire
  rw [show wire.length = 119 from Receipt.wire_length _ _] at reach
  rw [← reach]
  constructor
  · rintro ⟨f,n,g,l,i,u,rs,ok,le⟩
    have d := safe h launch ok
    obtain ⟨_,_,cost,_⟩ := d.budget
    obtain ⟨B,c⟩ := ServicePlatformSerialBudget.cursor_eq cost
    exact ⟨d.length,B,u.reads,le,c⟩
  · rintro ⟨len,B,j,le,c⟩
    obtain ⟨n,l,i,cost⟩ := ServicePlatformSerialCosts.available c
    obtain ⟨u,ok,rfl⟩ := realize h launch len cost scratch gf last t
    exact ⟨60,_,62,_,i,u,_,ok,le⟩

/-- One launch works for every DMA schedule, initial root, read cap and status stream. -/
theorem execute (h : ServicePlatform.Handoff initial ram) :
    ∃ x k, (∀ pad regs, ServicePlatformLaunch.Run ram (ServicePlatformSnapshot.image ram pad) regs x k) ∧
      k ≤ 829 ∧ ∀ scratch gf lsr s last t limit,
        AcceptedBy ram scratch gf lsr s last t limit ↔ s.length = k+49 ∧ 119 ≤ hits lsr limit := by
  obtain ⟨x,k,launch⟩ := ServicePlatformLaunch.uniform h
  exact ⟨x,k,launch,(launch ram id).bound,fun _ gf _ _ _ _ => threshold h (launch ram gf)⟩

#print axioms plan_eq
#print axioms exact
#print axioms planned
#print axioms threshold
#print axioms execute
end FormLang.Architecture.ServicePlatformPaidSerial
