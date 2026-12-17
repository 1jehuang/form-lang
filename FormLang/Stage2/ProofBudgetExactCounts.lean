import FormLang.Stage2.ProofBudgetStability

/-!
# Measuring the reached proof invocations

The bound is per invocation, not a sum over jobs. Keep the parser of the
last seen job even on rejection, but only include a checker after precheck.
The measurements come from guest returns. On an unaudited walk a missing
return supplies no measurement, so the maximum alone certifies nothing.
-/
namespace FormLang.Stage2.ProofDriver.Budget
open Artifact (Bytes)
open ProofJobs (Job)

variable {bs : Bytes} {fuel cmd n : Nat} {h m : RAM} {j : Job} {r : Invocation}

/-- Slot and full staged input, in call order and with multiplicity. -/
def reachedSlots (bs : Bytes) (fuel : Nat) (h : RAM) : List (Nat × RAM) :=
  let io := ports bs fuel
  (run h io).seen.flatMap fun j =>
    (parser j.kind,parserInput h j) ::
      if precheck h io j = 0 then [(parser j.kind + 1,restore h (frame h io j))] else []

theorem mem_reachedSlots : (cmd,m) ∈ reachedSlots bs fuel h ↔
    ∃ j ∈ (run h (ports bs fuel)).seen,
      (cmd = parser j.kind ∧ m = parserInput h j) ∨
      (precheck h (ports bs fuel) j = 0 ∧ cmd = parser j.kind + 1 ∧
        m = restore h (frame h (ports bs fuel) j)) := by
  simp only [reachedSlots,List.mem_flatMap,List.mem_cons,Prod.mk.injEq]
  refine exists_congr fun j => and_congr_right' ?_
  by_cases pre : precheck h (ports bs fuel) j = 0 <;> simp [pre]

theorem parser_mem (seen : j ∈ (run h (ports bs fuel)).seen) :
    (parser j.kind,parserInput h j) ∈ reachedSlots bs fuel h :=
  mem_reachedSlots.mpr ⟨j,seen,.inl ⟨rfl,rfl⟩⟩

theorem checker_mem (called : Called h (ports bs fuel) j) :
    (parser j.kind + 1,restore h (frame h (ports bs fuel) j)) ∈ reachedSlots bs fuel h :=
  mem_reachedSlots.mpr ⟨j,called.1,.inr ⟨called.2,rfl,rfl⟩⟩

/-- An audit supplies both a bounded return and clean arithmetic on every
reached slot. Neither one says that the guest accepted the proof. -/
theorem slot_clear (tests : audit bs fuel h = true) (hit : (cmd,m) ∈ reachedSlots bs fuel h) :
    clear bs fuel cmd m = true := by
  obtain ⟨j,seen,job⟩ := mem_reachedSlots.mp hit
  have both := audit_iff.mp tests j seen
  rcases job with ⟨rfl,rfl⟩ | ⟨pre,rfl,rfl⟩
  · exact both.1
  exact both.2 pre

def reachedCounts (bs : Bytes) (fuel : Nat) (h : RAM) : List Nat :=
  (reachedSlots bs fuel h).filterMap fun s => (invoke bs fuel s.1 s.2).map (·.count)

def peak (bs : Bytes) (fuel : Nat) (h : RAM) : Nat :=
  (reachedCounts bs fuel h).max?.getD 0

theorem mem_reachedCounts : n ∈ reachedCounts bs fuel h ↔
    ∃ cmd m r, (cmd,m) ∈ reachedSlots bs fuel h ∧ invoke bs fuel cmd m = some r ∧ r.count = n := by
  simp only [reachedCounts,List.mem_filterMap,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨cmd,m⟩,hit,r,ran,count⟩
    exact ⟨cmd,m,r,hit,ran,count⟩
  rintro ⟨cmd,m,r,hit,ran,count⟩
  exact ⟨(cmd,m),hit,r,ran,count⟩

theorem count_le_peak (hit : (cmd,m) ∈ reachedSlots bs fuel h) (ran : invoke bs fuel cmd m = some r) :
    r.count ≤ peak bs fuel h :=
  List.le_max?_getD_of_mem (mem_reachedCounts.mpr ⟨cmd,m,r,hit,ran,rfl⟩)

theorem Return.count_le_peak (ret : Return bs fuel cmd m r) (ok : LinuxSeed.verify bs = true)
    (hit : (cmd,m) ∈ reachedSlots bs fuel h) : r.count ≤ peak bs fuel h :=
  Budget.count_le_peak hit ((invoke_iff ok).mpr ret)

theorem peak_empty (empty : (run h (ports bs fuel)).seen = []) : peak bs fuel h = 0 := by
  simp [peak,reachedCounts,reachedSlots,empty]

theorem peak_le (ok : LinuxSeed.verify bs = true) : peak bs fuel h ≤ fuel := by
  unfold peak
  cases largest : (reachedCounts bs fuel h).max? with
  | none => exact Nat.zero_le _
  | some n =>
    obtain ⟨_,_,_,_,ran,rfl⟩ := mem_reachedCounts.mp (List.max?_mem largest)
    exact ((invoke_iff ok).mp ran).count

theorem peak_attained (ok : LinuxSeed.verify bs = true) (tests : audit bs fuel h = true)
    (nonempty : (run h (ports bs fuel)).seen ≠ []) :
    ∃ cmd m r, (cmd,m) ∈ reachedSlots bs fuel h ∧ Return bs fuel cmd m r ∧
      HostedProof.Clean bs cmd r ∧ r.count = peak bs fuel h := by
  obtain ⟨j,seen⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨v,ran,_⟩ := clear_iff.mp (slot_clear tests (parser_mem seen))
  have occurs : v.count ∈ reachedCounts bs fuel h :=
    mem_reachedCounts.mpr ⟨_,_,v,parser_mem seen,ran,rfl⟩
  obtain ⟨n,largest⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_mem occurs)
  obtain ⟨cmd,m,r,hit,ret,count⟩ := mem_reachedCounts.mp (List.max?_mem largest)
  obtain ⟨s,same,clean⟩ := clear_iff.mp (slot_clear tests hit)
  obtain rfl := Option.some.inj (same.symm.trans ret)
  exact ⟨cmd,m,_,hit,(invoke_iff ok).mp ret,clean,by rw [peak,largest]; exact count⟩

end FormLang.Stage2.ProofDriver.Budget
