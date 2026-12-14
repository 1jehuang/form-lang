import FormLang.Experiments.Utf8Min

namespace FormLang.Utf8Min

/-- A classifier may read any one of three nibbles per lookup and compute
    freely on the results. Charge one for each (fixed, nonadaptive) lookup.
    The decision need only preserve zero/nonzero. -/
inductive Source where | hi | lo | cur deriving DecidableEq

def read (p : Point) : Source → Nibble
  | .hi => p.hi
  | .lo => p.lo
  | .cur => p.cur

def sufficient (xs : List Source) := ∀ p q, (∀ i ∈ xs, read p i = read q i) →
  (flagged p ↔ flagged q)

private instance (p : Point) (b : Fin 8) : Decidable (reference.hit p b) := by
  unfold Tables.hit; infer_instance
private instance (p : Point) : Decidable (flagged p) := by unfold flagged; infer_instance

-- With one nibble hidden these pairs are indistinguishable.
private theorem essential (i : Source) : ∃ p q, flagged p ∧ ¬ flagged q ∧
    ∀ j, j ≠ i → read p j = read q j := by
  cases i with
  | hi => exact ⟨⟨13,2,0⟩, ⟨0,2,0⟩, by decide, by decide, by intro j; cases j <;> simp [read]⟩
  | lo => exact ⟨⟨12,0,8⟩, ⟨12,2,8⟩, by decide, by decide, by intro j; cases j <;> simp [read]⟩
  | cur => exact ⟨⟨0,0,8⟩, ⟨0,0,0⟩, by decide, by decide, by intro j; cases j <;> simp [read]⟩

def indices : List Source := [.hi, .lo, .cur]

theorem lookup_minimum : sufficient indices ∧ ∀ xs, sufficient xs → indices.length ≤ xs.length := by
  constructor
  · rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    have h₁ : a = d := h .hi (by decide)
    have h₂ : b = e := h .lo (by decide)
    have h₃ : c = f := h .cur (by decide)
    subst d; subst e; subst f; rfl
  · intro xs h
    apply List.Nodup.length_le_of_subset (by decide : indices.Nodup)
    intro i _
    apply Classical.byContradiction
    intro absent
    obtain ⟨p,q,hp,hq,e⟩ := essential i
    exact hq ((h p q (fun j hj => e j (by rintro rfl; contradiction))).mp hp)

-- Lane semantics of the two VPSUBUSBs, VPOR and VPAND in the kernel.
def sat (x y : BitVec 8) := if x < y then 0 else x - y

theorem sign_mask (q r : BitVec 8) :
    ((sat q 96 ||| sat r 112) &&& 128) = (if q ≥ 224 ∨ r ≥ 240 then 128 else 0) := by
  unfold sat; bv_decide

end FormLang.Utf8Min
