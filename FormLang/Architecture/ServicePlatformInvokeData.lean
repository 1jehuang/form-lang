import FormLang.Backend.X64GuestAccess
import FormLang.Backend.X64Invoke

namespace FormLang.Architecture.ServicePlatformInvokeData
open Backend.X64

-- The wrapper is straight-line outside [7,75). Branches cannot enter the prologue.
private def valid (p : Int) : XInstr → Bool
  | .jmp o | .jz o => decide (7 ≤ p ∧ p < 75 ∧ 7 ≤ p + o)
  | .ld _ _ => decide (7 ≤ p ∧ p < 75)
  | _ => true

private theorem layout : Invoke.program.zipIdx.all (fun z => valid z.2 z.1) := by decide

private theorem site {p i} (f : fetchX Invoke.program p = some i) : valid p i := by
  unfold fetchX at f
  split at f <;> try contradiction
  rename_i hp
  have m : (i,p.toNat) ∈ Invoke.program.zipIdx :=
    List.mem_of_getElem? (i := p.toNat) (by simp [List.getElem?_zipIdx,f])
  simpa only [Int.toNat_of_nonneg hp] using List.all_eq_true.mp layout _ m

private theorem edge {p r i x} (f : fetchX Invoke.program p = some i)
    (a : next i p x = some r) : r = p + 1 ∨ (7 ≤ p ∧ p < 75 ∧ 7 ≤ r) := by
  have v := site f
  cases i <;> simp only [next, Option.some.injEq, reduceCtorEq] at a <;> try exact .inl a.symm
  all_goals simp only [valid, decide_eq_true_eq] at v
  all_goals first | omega | split at a <;> omega

private theorem strip {p x z n q y k d a}
    (front : XSteps Invoke.program p x 7 z n) (len : p + n = 7)
    (pre : XSteps Invoke.program p x q y k) (f : fetchX Invoke.program q = some (.ld d a)) :
    ∃ m, XSteps Invoke.program 7 z q y m := by
  generalize he : (7 : Int) = endPC at front
  induction front generalizing k with
  | refl => exact ⟨_,pre⟩
  | @step pc s i r _ _ n g b _ ih =>
    have l : pc < 7 := by omega
    cases pre with
    | refl => have v := site f; simp [valid] at v; omega
    | step g' b' rest =>
      cases Option.some.inj (g.symm.trans g')
      cases Option.some.inj (b.symm.trans b')
      have := edge g b
      apply ih <;> first | assumption | omega

private theorem bodyFetch {p i} (lo : 7 ≤ p) (hi : p < 75)
    (f : fetchX Invoke.program p = some i) : fetchX guestProgram (p-7) = some i := by
  let core := guestProgram.dropLast
  have len : core.length = 68 := rfl
  have proLen : (pro 0).length = 7 := rfl
  change fetchX (pro 0 ++ (core ++ (Invoke.suffix ++ [.ret]))) p = some i at f
  change fetchX (core ++ [.ret]) (p-7) = some i
  unfold fetchX at f ⊢
  rw [ite_eq_left (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega), show p.toNat - (pro 0).length = (p-7).toNat by omega] at f
  rw [ite_eq_left (by omega), List.getElem?_append_left (by omega)]
  exact f

private theorem project {p x q y k d a} (pre : XSteps Invoke.program p x q y k)
    (f : fetchX Invoke.program q = some (.ld d a)) (lo : 7 ≤ p) :
    p < 75 ∧ XSteps guestProgram (p-7) x (q-7) y k := by
  induction pre with
  | refl => have v := site f; simp [valid] at v; exact ⟨v.2,.refl⟩
  | @step pc s i r _ _ _ g b _ ih =>
    have := edge g b
    obtain ⟨hr,run⟩ := ih f (by omega)
    have hi : pc < 75 := by omega
    refine ⟨hi,.step (bodyFetch lo hi g) ?_ run⟩
    cases i <;> simp only [next, Option.some.injEq, reduceCtorEq] at b ⊢ <;>
      first | omega | cases hz : s.zf <;> simp [hz] at b ⊢ <;> omega

/-- Every ordinary load in Invoke is a paired payload read in the standalone body. -/
theorem load {b t q x p y k d a} (h : PairedService.Input b t q)
    (e : Guest.Low.Entry b t q (execL (pro 0) x)) (pre : XSteps Invoke.program 0 x p y k)
    (f : fetchX Invoke.program p = some (.ld d a)) : ∃ j, Guest.Access.Read b t q 10 y d a j := by
  have front : XSteps Invoke.program 0 x 7 (execL (pro 0) x) 7 :=
    run_seq Invoke.program Invoke.body (pro 0) [] x rfl (by decide)
  obtain ⟨_,rest⟩ := strip front rfl pre f
  have v := site f
  simp [valid] at v
  obtain ⟨j,read⟩ := Guest.Access.every_load h e (project rest f (by decide)).2 (bodyFetch v.1 v.2 f)
  rw [read.site.1] at read
  exact ⟨j,read⟩

end FormLang.Architecture.ServicePlatformInvokeData
