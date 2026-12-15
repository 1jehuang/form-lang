import FormLang.Architecture.ServicePlatformDone

namespace FormLang.Architecture.ServicePlatformSerialBudget
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Backend.X64StagedRun (wire)
open ServicePlatformQueue (cursor same_ready)
open ServicePlatformFinal (Complete)
open ServicePlatformFinalRun (End)
open ServicePlatformDma (Schedule Batch)

/-- Instruction budgets for the two receipt rows and DONE through debug OUT. -/
def Costs (lsr : Nat → Nat) (j n l i : Nat) : Prop :=
  ∃ B a d, cursor lsr B 0 (Receipt.line 0x201000 1 42) = some a ∧
    cursor lsr B a (Receipt.line 0x202000 1 255) = some d ∧
    cursor lsr B d (Receipt.banner true) = some j ∧
    n = 715 + 3*a ∧ l = 716 + 3*(d-a) ∧ i = 173 + 3*(j-d)

variable {lsr : Nat → Nat} {j n l i j₂ n₂ l₂ i₂ : Nat}

theorem unique : Costs lsr j n l i → Costs lsr j₂ n₂ l₂ i₂ →
    j = j₂ ∧ n = n₂ ∧ l = l₂ ∧ i = i₂ := by
  rintro ⟨_,a,d,ha,hd,hj,rfl,rfl,rfl⟩ ⟨_,b,e,hb,he,hk,rfl,rfl,rfl⟩
  have same : ∀ k, BootSerialReturn.thre (lsr k) ↔ BootSerialReturn.thre (lsr k) := fun _ => Iff.rfl
  obtain rfl := same_ready same ha hb
  obtain rfl := same_ready same hd he
  obtain rfl := same_ready same hj hk
  exact ⟨rfl,rfl,rfl,rfl⟩

variable {ram : Bytes} {x : XSt} {B k : Nat} {gf : Nat → Nat}
  {scratch : Sys.X86Trap.St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {s : Schedule} {last : Batch}
  {t : Sys.KBootPages.Tenant} {r : End}

theorem actual (h : Complete ram x scratch gf retire p k j s last t r) :
    Costs lsr j p.a.m p.d.m (ServicePlatformDone.fuel p j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_,_,_,b,_⟩ := h.chain
  refine ⟨B,r.first.reads,r.first.reads + r.second.reads,?_,?_,?_,h.prices.1,?_,?_⟩
  · rw [← a.receipt, a.cursor]
  · rw [← b.receipt, a.matchesReads]
    have second := ServicePlatformQueue.shift lsr B p.a.t.reads 0 (ServicePortLog.writes r.second.log)
    rw [Nat.add_zero, b.cursor] at second
    exact second
  · have full := h.checked.cursor
    change cursor lsr B 0 (ServicePlatformFinalReply.rows r ++ Receipt.banner true) = some j at full
    rw [ServicePlatformQueue.append, ServicePlatformFinalReply.cursor h, Option.bind_some] at full
    exact full
  · rw [Nat.add_sub_cancel_left, h.prices.2]
  · rw [ServicePlatformDone.fuel, ServicePlatformDoneCursor.reads h]

theorem cursor_eq (c : Costs lsr j n l i) : ∃ B, cursor lsr B 0 wire = some j := by
  obtain ⟨B,a,d,ha,hd,hj,_⟩ := c
  refine ⟨B,?_⟩
  change cursor lsr B 0 (Receipt.line 0x201000 1 42 ++
    (Receipt.line 0x202000 1 255 ++ Receipt.banner true)) = some j
  rw [ServicePlatformQueue.append, ha, Option.bind_some, ServicePlatformQueue.append,
    hd, Option.bind_some, hj]

#print axioms Costs
#print axioms unique
#print axioms actual
#print axioms cursor_eq
end FormLang.Architecture.ServicePlatformSerialBudget
