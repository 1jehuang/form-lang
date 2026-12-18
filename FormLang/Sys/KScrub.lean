import FormLang.Sys.Exec

/-!
Invocation reset. r0 is a word index, r1 a word count. The caller owns the
half-open range exclusively. No assumptions on its contents or scratch registers.
The model uses total Nat memory. See scripts/kscrub/README.md for native bounds.
-/
namespace FormLang.Sys.KScrub
open Isa Sys

-- Statement witness for KernelReset.form, not a source generator.
private def setup : Stmt :=
  .seq (.seq (.seq (.basic (.li 16 1)) (.basic (.li 17 0))) (.basic (.add 18 1 17)))
    (.basic (.add 19 0 17))
private def body : Stmt :=
  .seq (.seq (.basic (.st 19 17)) (.basic (.add 19 19 16))) (.basic (.sub 18 18 16))
def scrub : Stmt := .seq setup (.whilenz 18 body)

/-- Form ISA counts including the final zero test. -/
def scrubCost (n : Nat) : Cost Res := mk (5 + 5*n) 0 n (2*n + 1) 0

-- Only instructions, stores and branches contribute to the reset cost.
private theorem add_cost (i s b j t c : Nat) :
    mk i 0 s b + mk j 0 t c = mk (i+j) 0 (s+t) (b+c) := by simp_cost

private theorem iterations_cost (n : Nat) :
    nsm n (brC + scost body + brC) = mk (5*n) 0 n (2*n) := by
  induction n with
  | zero => simp_cost
  | succ n ih =>
    have step : brC + scost body + brC = mk 5 0 1 2 := by simp_cost
    rw [nsm, ih, step, add_cost, Nat.mul_succ, Nat.mul_succ]
    rw [Nat.add_comm 5, Nat.add_comm 1, Nat.add_comm 2]

private theorem cost (n : Nat) : scrubCost n =
    scost setup + (nsm n (brC + scost body + brC) + brC) := by
  have init : scost setup = mk 4 0 0 0 := by simp_cost
  rw [init, iterations_cost, brC, add_cost, add_cost, scrubCost]
  rw [Nat.add_comm (5*n) 1, ← Nat.add_assoc]
  simp only [Nat.add_zero, Nat.zero_add]

/-- The first `m` words have been erased, and nothing else has changed. -/
def Cleared (s t : MSt) (m : Nat) : Prop :=
  ∀ j, t.mem j = if s.regs 0 ≤ j ∧ j < s.regs 0 + m then 0 else s.mem j

def Preserved (s t : MSt) : Prop := ∀ i, i < 16 ∨ 19 < i → t.regs i = s.regs i

private theorem upd_outside {i : Nat} (hi : i < 16 ∨ 19 < i) (f : Nat → Nat) (r v : Nat)
    (lo : 16 ≤ r) (high : r ≤ 19) : upd f r v i = f i := by
  apply ite_eq_right
  rintro rfl
  exact hi.elim (Nat.not_lt_of_ge lo) (Nat.not_lt_of_ge high)

private structure Inv (s : MSt) (k : Nat) (t : MSt) : Prop where
  bound : k ≤ s.regs 1
  one : t.regs 16 = 1
  zero : t.regs 17 = 0
  left : t.regs 18 = k
  ptr : t.regs 19 = s.regs 0 + (s.regs 1 - k)
  frame : Preserved s t
  mem : Cleared s t (s.regs 1 - k)

private theorem advance {s t : MSt} {k : Nat} (h : Inv s (k+1) t) :
    Inv s k (srun body t) := by
  have next : s.regs 1 - k = s.regs 1 - (k+1) + 1 := by
    rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.le_sub_of_add_le' h.bound)]
  constructor
  · exact Nat.le_of_succ_le h.bound
  · exact h.one
  · exact h.zero
  · change t.regs 18 - t.regs 16 = k
    rw [h.left, h.one, Nat.succ_sub_one]
  · change t.regs 19 + t.regs 16 = _
    rw [h.one, next, ← Nat.add_assoc, h.ptr]
  · intro i hi
    change upd (upd t.regs 19 (t.regs 19 + t.regs 16)) 18 (t.regs 18 - t.regs 16) i = _
    simp (disch := decide) only [upd_outside hi, h.frame i hi]
  · intro j
    change upd t.mem (t.regs 19) (t.regs 17) j = _
    rw [upd, h.zero, next, ← Nat.add_assoc, ← h.ptr]
    -- Extending the half-open interval changes membership only at the old pointer.
    by_cases hj : j = t.regs 19
    · subst j
      have lo : s.regs 0 ≤ t.regs 19 := by rw [h.ptr]; exact Nat.le_add_right _ _
      rw [ite_eq_left rfl, ite_eq_left ⟨lo, Nat.lt_succ_self _⟩]
    · rw [ite_eq_right hj, h.mem j, ← h.ptr]
      simp only [Nat.add_one, Nat.lt_succ_iff_lt_or_eq, hj, or_false]

theorem scrub_spec (s : MSt) :
    ∃ t, Eval scrub s t (scrubCost (s.regs 1)) ∧
      Cleared s t (s.regs 1) ∧ Preserved s t := by
  have init : Inv s (s.regs 1) (srun setup s) := by
    constructor
    · exact Nat.le_refl _
    · rfl
    · rfl
    · rfl
    · rw [Nat.sub_self]; rfl
    · intro i hi
      change upd (upd (upd (upd s.regs 16 1) 17 0) 18 (s.regs 1)) 19 (s.regs 0) i = _
      simp (disch := decide) only [upd_outside hi]
    · intro j
      rw [Nat.sub_self, Nat.add_zero, ite_eq_right (fun h => Nat.not_lt_of_ge h.1 h.2)]
      rfl
  obtain ⟨t, he, ht⟩ := while_exact (r := 18) (body := body) (c := scost body) (Inv s)
    (fun _ h => h.left) (fun _ _ h =>
      ⟨by rw [h.left]; exact Nat.succ_ne_zero _, _, straight_eval body rfl _, advance h⟩) _ _ init
  rw [scrub, cost]
  exact ⟨t, .seq (straight_eval setup rfl _) he, ht.mem, ht.frame⟩

theorem scrub_isa (s : MSt) :
    ∃ t, Steps (compile scrub) 0 s (compile scrub).length t
      (scrubCost (s.regs 1)) ∧ Cleared s t (s.regs 1) ∧ Preserved s t := by
  obtain ⟨t, he, hm, hp⟩ := scrub_spec s
  exact ⟨t, compile_run he, hm, hp⟩

/-- Characterize any completed run, not just one witness. -/
theorem result {s t : MSt} {c : Cost Res} (he : Eval scrub s t c) :
    c = scrubCost (s.regs 1) ∧ Cleared s t (s.regs 1) ∧ Preserved s t := by
  obtain ⟨u, hu, hm, hp⟩ := scrub_spec s
  obtain ⟨rfl, rfl⟩ := Eval.det he hu
  exact ⟨rfl, hm, hp⟩

theorem full_clear {s t : MSt} {c : Cost Res} (he : Eval scrub s t c)
    (k : Nat) (hk : k < s.regs 1) : t.mem (s.regs 0 + k) = 0 := by
  rw [(result he).2.1, ite_eq_left ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩]

theorem isolation {s t : MSt} {c : Cost Res} (he : Eval scrub s t c)
    (j : Nat) (hj : j < s.regs 0 ∨ s.regs 0 + s.regs 1 ≤ j) : t.mem j = s.mem j := by
  rw [(result he).2.1, ite_eq_right]
  intro h
  exact hj.elim (Nat.not_lt_of_ge h.1) (Nat.not_le_of_lt h.2)

/-- Different private histories, even different incoming scratch values. Once
registers are reinitialized for reuse, any next statement sees the same state. -/
theorem reuse {a b x y : MSt} {c d : Cost Res}
    (ha : Eval scrub a x c) (hb : Eval scrub b y d)
    (base : a.regs 0 = b.regs 0) (len : a.regs 1 = b.regs 1)
    (outside : ∀ j, j < a.regs 0 ∨ a.regs 0 + a.regs 1 ≤ j → a.mem j = b.mem j) :
    c = d ∧ x.mem = y.mem ∧ ∀ (next : Stmt) regs t cost,
      Eval next ⟨regs, x.mem⟩ t cost ↔ Eval next ⟨regs, y.mem⟩ t cost := by
  have hm : x.mem = y.mem := by
    funext j
    rw [(result ha).2.1, (result hb).2.1, ← base, ← len]
    split
    · rfl
    · rename_i hj
      exact outside j ((Nat.lt_or_ge j _).imp_right fun lo =>
        Nat.le_of_not_gt (fun lt => hj ⟨lo, lt⟩))
  exact ⟨by rw [(result ha).1, (result hb).1, len], hm, by simp [hm]⟩

end FormLang.Sys.KScrub
