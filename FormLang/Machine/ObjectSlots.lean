import FormLang.Machine.ObjectPlan

namespace FormLang.Machine.ObjectSlots
open Obj ObjectMap ObjectPlan Isa

private theorem twice (r i : Nat) : swap r (swap r i) = i := by
  simp only [swap, beq_iff_eq]
  repeat' first | omega | split

private theorem base : Pool pool 16 where
  ids := by decide
  regs := by decide
  bounds := by
    intro i x h
    have b : ∀ p ∈ pool, p.1 < 27 ∧ p.2 ≤ 12 ∧ p.2 ≠ 4 := by decide
    exact b (i,x) h
  args := by
    intro i h
    exact (show ∀ j : Fin 6, (j.val, arg j.val) ∈ pool by decide) ⟨i,h⟩
  rax := by decide

theorem permuted {r : Nat} (lo : 6 ≤ r) (hi : r < 27) : Pool (slots pool r) r := by
  have perm := slots_perm pool r
  constructor
  · apply (perm.map Prod.fst).nodup_iff.mpr
    rw [List.map_map]
    change (pool.map (swap r ∘ Prod.fst)).Nodup
    rw [← List.map_map]
    apply base.ids.map
    intro i j ne h
    apply ne
    simpa only [twice] using congrArg (swap r) h
  · apply (perm.map Prod.snd).nodup_iff.mpr
    rw [List.map_map]
    exact base.regs
  · intro i x h
    obtain ⟨⟨j,y⟩, hj, eq⟩ := List.mem_map.mp (perm.mem_iff.mp h)
    cases eq
    obtain ⟨b, bs⟩ := base.bounds j y hj
    refine ⟨?_, bs⟩
    simp only [swap]
    repeat' first | omega | split
  · intro i h
    apply perm.mem_iff.mpr
    refine List.mem_map.mpr ⟨(i,arg i), base.args i h, ?_⟩
    simp [swap, show i ≠ 16 by omega, show i ≠ r by omega]
  · exact perm.mem_iff.mpr (List.mem_map.mpr ⟨(16,0), base.rax, by simp [swap]⟩)

end FormLang.Machine.ObjectSlots
