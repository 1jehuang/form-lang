import FormLang.Stage2.LogicInstanceGuestEntry

/-!
# From memo rows to table slices

`core` is the immutable state at `tables`, not the initial interner. This
separates the two scans. As the second scan progresses, only binder fields
and the newly appended table cells change. Earlier table slices are ordered
even when their memo rows coincide or their lengths are zero.
-/
namespace FormLang.Stage2.LogicParserGuest.Instances
open Radix LogicCheck Tactics

abbrev ptr (s : St) (p : Nat) := s.mem (p+524289)

structure Chunk (d : Plan) (core s : St) (p : Nat) : Prop where
  low : core.regs R.out ≤ ptr s p
  high : ptr s p + d.width ≤ s.regs R.out
  tag : s.mem (p+524288) = 3
  count : s.mem (p+524290) = d.width
  entries : ∀ i, i < d.width →
    s.mem (ptr s p+i+524288) = core.mem (d.slot (d.left p) i)

structure Packing (d : Plan) (core s : St) (pc : Nat) : Prop extends Header d s where
  complete : Complete d core
  low : core.regs R.out ≤ s.regs R.out
  high : s.regs R.out ≤ 1548866
  scratch : ∀ j, j < 260000 ∨ 5000000 ≤ j → s.mem j = core.mem j
  original : ∀ {p}, d.RowAt p → (pc ≤ p ∨ d.tag p ≠ 3) → fields s.mem p = fields core.mem p
  copies : ∀ j, d.stop+524288 ≤ j → j < core.regs R.out+524288 → s.mem j = core.mem j
  small : ∀ j, core.regs R.out+524288 ≤ j → j < s.regs R.out+524288 → s.mem j < 2^64
  done : ∀ {p}, d.RowAt p → p < pc → d.tag p = 3 → Chunk d core s p
  ordered : ∀ {p q}, d.RowAt p → d.RowAt q → p < q → q < pc → d.tag p = 3 → d.tag q = 3 →
    ptr s p + d.width ≤ ptr s q

/-- Exact write footprint of one outer loop iteration. -/
structure Batch (d : Plan) (core s t : St) (pc : Nat) : Prop where
  q : t.regs R.q = s.regs R.q
  idx : t.regs R.indices = s.regs R.indices
  grow : s.regs R.out ≤ t.regs R.out
  high : t.regs R.out ≤ 1548866
  frame : ∀ j, j ≠ pc+524289 → j ≠ pc+524290 →
    (j < s.regs R.out+524288 ∨ t.regs R.out+524288 ≤ j) → t.mem j = s.mem j
  skip : d.tag pc ≠ 3 → t.mem = s.mem ∧ t.regs R.out = s.regs R.out
  put : d.tag pc = 3 → t.regs R.out = s.regs R.out + d.width ∧
    ptr t pc = s.regs R.out ∧ Chunk d core t pc

variable {d : Plan} {core s t : St} {pc p q : Nat}

namespace Packing

theorem start (h : Complete d s) : Packing d s (setReg s R.pc (s.mem 5002)) d.first := by
  have := h.upper
  refine ⟨h.toHeader.frame rfl rfl (fun _ _ => rfl),h,Nat.le_refl _,
    show s.regs R.out ≤ 1548866 by omega,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,
    fun _ lo hi => False.elim (Nat.not_lt.mpr lo hi),?_,?_⟩
  · intro p row lt; exact False.elim (Nat.not_lt.mpr row.1 lt)
  · intro p q _ row _ lt; exact False.elim (Nat.not_lt.mpr row.1 lt)

variable (h : Packing d core s pc) (row : d.RowAt pc) (step : Batch d core s t pc)
include h row step

private theorem other (rp : d.RowAt p) (ne : p ≠ pc) : fields t.mem p = fields s.mem p := by
  have high : p+3 ≤ d.stop := rp.2.1
  have := h.complete.lower
  have := h.low
  have sep : p+3 ≤ pc ∨ pc+3 ≤ p := by
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact .inl (Plan.apart rp row lt)
    · exact .inr (Plan.apart row rp gt)
  exact fields_eq fun j lo hi => step.frame j (by omega) (by omega) (.inl (by omega))

private theorem older (rp : d.RowAt p) (lt : p < pc) : ptr t p = ptr s p :=
  congrArg (fun x => x.2.1) (h.other row step rp (Nat.ne_of_lt lt))

private theorem previous (rp : d.RowAt p) (lt : p < pc) (tag : d.tag p = 3) : Chunk d core t p := by
  have chunk := h.done rp lt tag
  have old := h.other row step rp (Nat.ne_of_lt lt)
  have eq := h.older row step rp lt
  refine ⟨by rw [eq]; exact chunk.low,by rw [eq]; exact Nat.le_trans chunk.high step.grow,
    (congrArg Prod.fst old).trans chunk.tag,(congrArg (fun x => x.2.2) old).trans chunk.count,?_⟩
  intro i hi
  have := chunk.low
  have := chunk.high
  have := h.complete.lower
  have : pc+3 ≤ d.stop := row.2.1
  rw [eq,step.frame _ (by omega) (by omega) (.inl (by omega)),chunk.entries i hi]

private theorem appended (j : Nat) (lo : s.regs R.out+524288 ≤ j) (hi : j < t.regs R.out+524288) :
    t.mem j < 2^64 := by
  by_cases tag : d.tag pc = 3
  · obtain ⟨out,base,chunk⟩ := step.put tag
    obtain ⟨orig,b,seen⟩ := Plan.binder row tag
    let i := j - (s.regs R.out+524288)
    have bound : i < d.width := by unfold i; omega
    have eq : j = ptr t pc + i + 524288 := by unfold i; omega
    rw [eq,chunk.entries i bound]
    exact (h.complete.entry orig seen bound).small h.complete.toState
  have := (step.skip tag).2
  omega

private theorem order (rp : d.RowAt p) (rq : d.RowAt q) (lt : p < q) (hi : q < pc+3)
    (tp : d.tag p = 3) (tq : d.tag q = 3) : ptr t p + d.width ≤ ptr t q := by
  by_cases eq : q = pc
  · subst q
    rw [h.older row step rp lt,(step.put tq).2.1]
    exact (h.done rp lt tp).high
  have below : q < pc := by
    rcases Nat.lt_or_gt_of_ne eq with l | g
    · exact l
    exact False.elim (Nat.not_lt.mpr (Plan.apart row rq g) hi)
  rw [h.older row step rp (by omega),h.older row step rq below]
  exact h.ordered rp rq lt below tp tq

theorem advance : Packing d core t (pc+3) := by
  have lo : d.first ≤ pc := row.1
  have hi : pc+3 ≤ d.stop := row.2.1
  have := h.complete.lower
  have := h.low
  have := step.high
  refine ⟨h.toHeader.frame step.q step.idx (fun j zone =>
    step.frame j (by omega) (by omega) (.inl (by omega))),h.complete,Nat.le_trans h.low step.grow,
    step.high,?_,?_,?_,?_,?_,h.order row step⟩
  · intro j zone
    have := d.bounds
    exact (step.frame j (by omega) (by omega) (by omega)).trans (h.scratch j zone)
  · intro p rp keep
    by_cases eq : p = pc
    · subst p
      have ne : d.tag pc ≠ 3 := keep.resolve_left (by omega)
      rw [(step.skip ne).1,h.original row (.inr ne)]
    exact (h.other row step rp eq).trans (h.original rp (keep.imp_left fun _ => by omega))
  · intro j l u
    exact (step.frame j (by omega) (by omega) (.inl (by omega))).trans (h.copies j l u)
  · intro j l u
    by_cases before : j < s.regs R.out+524288
    · rw [step.frame j (by omega) (by omega) (.inl before)]; exact h.small j l before
    exact h.appended row step j (by omega) u
  · intro p rp lt tag
    rcases Nat.lt_trichotomy p pc with before | rfl | after
    · exact h.previous row step rp before tag
    · exact (step.put tag).2.2
    exact False.elim (Nat.not_lt.mpr (Plan.apart row rp after) lt)

end Packing
end FormLang.Stage2.LogicParserGuest.Instances
