import FormLang.Experiments.MyersFrontier

/-! Symmetric first-exit certificates, using information already present in
    the raw horizontal carry stream. No hypothesis on the byte distribution. -/
namespace FormLang.MyersLeftEdge
open MyersCorridor MyersFrontier MyersUnary

/-- Advancing one column adds 1+H to F=D+j-i. Raw A=not PH and B=MH.
    Counting just 1-B is also safe but can lose a unit. -/
theorem raw_increment (h : Int) (valid : -1 ≤ h ∧ h ≤ 1) :
    let A : Int := if h = 1 then 0 else 1
    let B : Int := if h = -1 then 1 else 0
    1+h = 2-A-B ∧ 0 ≤ 1-B ∧ 1-B ≤ 1+h := by
  have : h = -1 ∨ h = 0 ∨ h = 1 := by omega
  rcases this with rfl|rfl|rfl <;> decide

/-- A scan need only provide a lower bound. Dropping unsampled increments
    is sound because an insertion can replace a removed diagonal. -/
theorem monotone (k : Mask) (a b cols : Bytes) :
    restricted k a b + b.length ≤ restricted k a (cols ++ b) + (cols ++ b).length := by
  induction cols with
  | nil => simp
  | cons y ys ih =>
    have step (xs : Bytes) : restricted k xs (ys ++ b) ≤ 1 + restricted k xs (y::(ys ++ b)) := by
      induction xs with
      | nil => simp [restricted]; omega
      | cons x xs inner =>
        have v : restricted k (x::xs) (ys ++ b) ≤ 1 + restricted k xs (ys ++ b) := by
          generalize ys ++ b = cs
          cases cs with
          | nil => cases xs <;> simp [restricted, Nat.add_comm]
          | cons => rw [restricted]; split <;> omega
        rw [restricted.eq_3 k x xs y (ys ++ b)]
        cases h : k xs.length (ys ++ b).length <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have := step a
    rw [List.cons_append, List.length_cons]
    omega

/-- No diagonal may land through the discarded columns, so the saved lower
    bound at the cut is inherited without decay at the next block. -/
theorem inherit_floor (k : Mask) (top cols rows : Bytes) (e : Nat)
    (known : e + top.length ≤ restricted k top cols + cols.length)
    (off : ∀ i, top.length ≤ i → i < (rows ++ top).length →
      ∀ j < cols.length, k i j = false) :
    e + (rows ++ top).length ≤ restricted k (rows ++ top) cols + cols.length := by
  induction rows with
  | nil => exact known
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons] at off ⊢
    have prev := ih (fun i hi h => off i hi (by omega))
    rw [vertical k x (xs ++ top) cols (off _ (by simp) (by omega))]
    omega

/-- Turn a lower bound at a cursor into a new safe prefix. `prior` covers
    every source before the cursor. For later sources use monotonicity of F. -/
def SafePrefix (k : Mask) (top text : Bytes) (T stop : Nat) :=
  ∀ ys : Bytes, ys <:+ text → ys.length < stop →
    T + ys.length < restricted k top ys + top.length

theorem advance (k : Mask) (top text cursor : Bytes) (T e : Nat)
    (pos : cursor <:+ text) (prior : SafePrefix k top text T cursor.length)
    (known : e + top.length ≤ restricted k top cursor + cursor.length) :
    SafePrefix k top text T (top.length - (T-e)/2) := by
  intro ys sub lt
  by_cases h : ys.length < cursor.length
  · exact prior ys sub h
  obtain ⟨more,rfl⟩ := List.suffix_of_suffix_length_le pos sub (by omega)
  have := monotone k top cursor more
  omega

/-- The first scan can start at the previous cut plus one row-block width
    (or just the static cut on first entry). Later scans never move back. -/
def cut (p T e : Nat) := p - (T-e)/2

theorem slide (p r e : Nat) (early : p ≤ r → e = 0) :
    cut p (2*r+1) e + min 64 (p+64-r) = cut (p+64) (2*r+1) e := by
  unfold cut
  by_cases h : p ≤ r
  · rw [early h]; omega
  · omega

theorem progress (p T e f : Nat) (inc : e ≤ f) :
    cut p T e ≤ cut p T f ∧ cut p T f ≤ p := by unfold cut; omega

/-- Previously certified sources remain harmless all the way down the grid. -/
theorem excluded (k : Mask) (top text rows ys : Bytes) (T stop : Nat)
    (safe : SafePrefix k top text T stop) (sub : ys <:+ text) (lt : ys.length < stop) :
    T < restricted k (rows ++ top) ys + ((rows ++ top).length - ys.length) := by
  have bound := safe ys sub lt
  have := envelope k top ys rows []
  simp only [List.nil_append] at this
  omega

/-- The left and right certificates are evaluated on the *same* masked grid.
    The right floor may be a minimum over all streams and lanes. -/
def CoveredBoth (k : Mask) (a b : Bytes) (T : Nat) :=
  ∀ xs ys : Bytes, xs <:+ a → ys <:+ b → k xs.length ys.length = false →
    ∃ top rows : Bytes, xs = rows ++ top ∧
      ((∃ stop, SafePrefix k top b T stop ∧ ys.length < stop) ∨
       (∃ e, e + b.length ≤ restricted k top b + top.length ∧
         (T-e)/2 + xs.length < ys.length))

theorem both_safe (k : Mask) (a b : Bytes) (T : Nat) (h : CoveredBoth k a b T) :
    CutSafe k a b (T+1) := by
  intro xs ys hx hy missed
  obtain ⟨top,rows,rfl,side⟩ := h xs ys hx hy missed
  rcases side with ⟨stop,safe,lt⟩ | ⟨e,known,lt⟩
  · have := excluded k top b rows ys T stop safe hy lt
    omega
  · obtain ⟨cols,rfl⟩ := hy
    have := right_cut (T:=T) top ys rows cols known (by omega) lt
    omega

/-- Tightening the left cut introduces no extra replays. -/
theorem trial (k : Mask) (a b : Bytes) (T : Nat) (len : a.length = b.length)
    (h : CoveredBoth k a b T) :
    (restricted k a b ≤ T ↔ distance a b ≤ T) ∧
    (restricted k a b ≤ T → restricted k a b = distance a b) := by
  have exactIf (fits : distance a b ≤ T) :=
    keep_optimal a b (both_safe k a b T h) (by omega) (by omega)
  have lo := lower k a b
  exact ⟨⟨Nat.le_trans lo, fun fits => (exactIf fits).symm ▸ fits⟩,
    fun accepted => exactIf (Nat.le_trans lo accepted)⟩

/-- Converting horizontal increments to a lower bound. `saved` need not be
    exact; any uncounted increments are permanently forfeited. -/
theorem scan (k : Mask) (top cursor extra : Bytes) (saved count : Nat)
    (lb : saved + top.length ≤ restricted k top cursor + cursor.length)
    (increments : count + restricted k top cursor ≤ restricted k top (extra ++ cursor) + extra.length) :
    saved + count + top.length ≤ restricted k top (extra ++ cursor) + (extra ++ cursor).length := by
  rw [List.length_append]
  omega

end FormLang.MyersLeftEdge

namespace FormLang.MyersLeftEdge
open MyersCorridor MyersFrontier

/-- Sharpness of the scalar certificate (not of the algorithm): before the
    cut every source has a lower bound strictly above T. If the certificate
    e is the only information retained, the very next source cannot be
    ruled out by this inequality. We cap the advance at row p. -/
theorem maximal (p T e j : Nat) (inRow : j < p) :
    j < cut p T e ↔ T < e + 2*(p-j) := by
  unfold cut
  omega

/-- At any stopping depth, retaining the last scanned lower bound rather
    than the unknown exact excess at the newly excluded end is sound. -/
theorem forgo (k : Mask) (top cursor tail : Bytes) (e : Nat)
    (lb : e + top.length ≤ restricted k top cursor + cursor.length) :
    e + top.length ≤ restricted k top (tail ++ cursor) + (tail ++ cursor).length :=
  Nat.le_trans lb (monotone k top cursor tail)

/-- A lower bound at the previous cut is sufficient to restart the next
    block. No carry before the previous cut has to be read again. -/
theorem restart (k : Mask) (top text cursor rows : Bytes) (T e : Nat)
    (pos : cursor <:+ text) (safe : SafePrefix k top text T cursor.length)
    (known : e + top.length ≤ restricted k top cursor + cursor.length)
    (off : ∀ i, top.length ≤ i → i < (rows ++ top).length →
      ∀ j < cursor.length, k i j = false) :
    SafePrefix k (rows ++ top) text T (cut (rows ++ top).length T e) := by
  apply advance k _ _ cursor T e pos _ (inherit_floor k top cursor rows e known off)
  intro ys sub lt
  have old := safe ys sub lt
  have h := envelope k top ys rows []
  simp only [List.nil_append] at h
  omega

end FormLang.MyersLeftEdge
