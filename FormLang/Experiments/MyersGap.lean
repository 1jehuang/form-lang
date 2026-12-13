import FormLang.Gap

/-! Resource gaps for full, independent, lane-padded Myers sweeps.
This is a relaxation, not a cost-complete refinement of an x86 processor.
An operation can retire up to `width` units of useful work at unit cost.
Competitors even get arbitrary repacking, free control flow and no overhead. -/
namespace FormLang.MyersGap

abbrev capacity (width : Nat) : Iface Unit where
  Op := Nat
  St := Nat
  step units progress := (progress + min width units, ⟨fun _ => 1⟩)

def demand (units : Nat) (before after : Nat) := before + units ≤ after

def charge (n : Nat) : Nat → Cost Unit := fun _ => ⟨fun _ => n⟩

def floorCost (units width : Nat) := (units + width - 1) / width

private theorem ceiling {units width n : Nat} (hw : 0 < width) :
    floorCost units width ≤ n ↔ units ≤ n * width := by
  rw [floorCost, Nat.div_le_iff_le_mul hw]
  omega

private theorem progress (w : Nat) (p : Prog Nat Nat) (s : Nat) :
    post (capacity w) p s ≤ s + (cost (capacity w) p s).get () * w := by
  induction p generalizing s with
  | skip => simp [post, cost, exec]
  | op u =>
    change s + min w u ≤ s + 1 * w
    omega
  | ite c p q hp hq =>
    simp only [post, cost, exec] at *
    split
    · exact hp s
    · exact hq s
  | seq p q hp hq =>
    rw [post_seq, cost_seq, Cost.add_get, Nat.add_mul]
    rw [← Nat.add_assoc]
    exact Nat.le_trans (hq _) (Nat.add_le_add_right (hp s) _)
  | rep n p hp =>
    induction n generalizing s with
    | zero => simp [post, cost, exec, iterC]
    | succ n ih =>
      change post (capacity w) (.rep n p) (post (capacity w) p s) ≤ _
      rw [cost_rep_succ, Cost.add_get, Nat.add_mul]
      rw [← Nat.add_assoc]
      exact Nat.le_trans (ih _) (Nat.add_le_add_right (hp s) _)

theorem lowerBound (units : Nat) {w : Nat} (hw : 0 < w) :
    LowerBound (capacity w) (demand units) (charge (floorCost units w)) := by
  intro q h s r
  cases r
  apply (ceiling hw).mpr
  have hq : s + units ≤ post (capacity w) q s := h s
  exact Nat.le_of_add_le_add_left (Nat.le_trans hq (progress w q s))

private theorem full (w n s : Nat) :
    post (capacity w) (.rep n (.op w)) s = s + n*w ∧
    (cost (capacity w) (.rep n (.op w)) s).get () = n := by
  induction n generalizing s with
  | zero => simp [post, cost, exec, iterC]
  | succ n ih =>
    change post (capacity w) (.rep n (.op w)) (s + min w w) = _ ∧ _
    rw [cost_rep_succ, Cost.add_get, Nat.succ_mul]
    have h := ih (s + min w w)
    change _ ∧ 1 + (cost (capacity w) (.rep n (.op w)) (s + min w w)).get () = _
    rw [h.1, h.2, Nat.min_self, Nat.add_assoc, Nat.add_comm w, Nat.add_comm 1]
    exact ⟨rfl, rfl⟩

/-- The floor is attainable *in the relaxation*; it may be impossible to
    realize all those packed operations together in a physical kernel. -/
theorem tight (units : Nat) {w : Nat} (hw : 0 < w) :
    Optimal (capacity w) (demand units) (.rep (floorCost units w) (.op w)) := by
  apply optimal_of_gap_zero (lowerBound units hw)
  · intro s
    change s + units ≤ _
    rw [(full _ _ _).1]
    exact Nat.add_le_add_left ((ceiling hw).mp (Nat.le_refl _)) _
  · intro s r
    cases r
    rw [Cost.add_zero, (full _ _ _).2]
    exact Nat.le_refl _

/-- Cost of one orientation, in bits advanced or scalar boundary transfers.
    Small patterns may use a single 16- or 32-bit lane. Multi-block patterns
    occupy 64 bits at every step, including their last partial block. -/
def padded (n : Nat) := if n ≤ 16 then 16 else if n ≤ 32 then 32 else 64 * floorCost n 64

def bits (a b : Nat) := padded a * b

def carries (a b : Nat) := (floorCost a 64 - 1) * b

abbrev Pair := Nat × Nat

def pairs : List Nat → List Pair
  | [] => []
  | a :: rest => rest.map (fun b => (a,b)) ++ pairs rest

def required (f : Nat → Nat → Nat) (xs : List Pair) :=
  (xs.map fun (a,b) => min (f a b) (f b a)).sum

/-- Charge one direction per indexed pair. Repeated lengths may choose
    different directions; no consistency constraint across pairs. -/
def oriented (f : Nat → Nat → Nat) (flip : Nat → Bool) : List Pair → Nat
  | [] => 0
  | (a,b) :: rest => (if flip 0 then f b a else f a b) + oriented f (fun i => flip (i+1)) rest

theorem direction (f : Nat → Nat → Nat) (xs : List Pair) (flip : Nat → Bool) :
    required f xs ≤ oriented f flip xs := by
  induction xs generalizing flip with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [required, List.map_cons, List.sum_cons, oriented]
    exact Nat.add_le_add (by split <;> omega) (ih _)

/-- The reported count is embedded as a program of that many slots in the
    relaxation. This does not assume all of the measured lanes were useful. -/
theorem within (units : Nat) {w : Nat} (hw : 0 < w) (count : Nat)
    (feasible : units ≤ count * w) :
    WithinGap (capacity w) (.rep count (.op w)) (charge (floorCost units w))
      (charge (count - floorCost units w)) := by
  intro s r
  cases r
  rw [Cost.add_get, (full _ _ _).2]
  exact Nat.le_of_eq (Nat.add_sub_of_le ((ceiling hw).mpr feasible)).symm

/-- Apply the resource bound to any full-sweep program, even with a different
    orientation and starting state. The capacity contract is explicit. -/
theorem fullSweepGap (f : Nat → Nat → Nat) (xs : List Pair) {w : Nat} (hw : 0 < w)
    (count : Nat) (feasible : required f xs ≤ count * w) (q : Prog Nat Nat)
    (hq : ∀ s, ∃ flip, s + oriented f flip xs ≤ post (capacity w) q s) (s : Nat) :
    count ≤ (cost (capacity w) q s).get () + (count - floorCost (required f xs) w) := by
  have meets : Meets (capacity w) (demand (required f xs)) q := by
    intro a
    obtain ⟨flip, h⟩ := hq a
    exact Nat.le_trans (Nat.add_le_add_left (direction f xs flip) a) h
  have h := gap_vs_any (lowerBound _ hw) (within _ hw count feasible) q meets s ()
  rw [(full _ _ _).2] at h
  exact h

/-- Single pair accounting units of each model. -/
def combined (a b : Nat) := bits a b + 64 * carries a b

/-- Checked data for the report. The proof is conditional on the caller's
    measured count and workload; no claim about instruction or cycle costs. -/
structure Certificate (units width count : Nat) where
  minimum : Nat
  slack : Nat
  lower : LowerBound (capacity width) (demand units) (charge minimum)
  upper : WithinGap (capacity width) (.rep count (.op width))
    (charge minimum) (charge slack)
  exactSum : minimum + slack = count
  attainable : Optimal (capacity width) (demand units) (.rep minimum (.op width))

def certify (units width count : Nat) : Option (Certificate units width count) :=
  if hw : 0 < width then
    if h : units ≤ count * width then
      some ⟨floorCost units width, count - floorCost units width,
        lowerBound units hw, within units hw count h,
        Nat.add_sub_of_le ((ceiling hw).mpr h), tight units hw⟩
    else none
  else none

end FormLang.MyersGap
