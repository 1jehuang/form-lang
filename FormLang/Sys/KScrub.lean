import FormLang.Sys.Core

/-!
Invocation reset. r0 is a word index, r1 a word count. The caller owns the
half-open range exclusively. No assumptions on its contents or scratch registers.
The model uses total Nat memory. See scripts/kscrub/README.md for native bounds.
-/
namespace FormLang.Sys.KScrub
open Isa Sys

def scrub : Sys Unit := do
  let one ← imm 1
  let zero ← imm 0
  let left ← add (arg 1) zero
  let p ← add (arg 0) zero
  whileNz left do
    store p zero
    setAdd p p one
    setSub left left one

private def setup : Stmt :=
  .seq (.seq (.seq (.basic (.li 16 1)) (.basic (.li 17 0))) (.basic (.add 18 1 17)))
    (.basic (.add 19 0 17))
private def body : Stmt :=
  .seq (.seq (.basic (.st 19 17)) (.basic (.add 19 19 16))) (.basic (.sub 18 18 16))
private theorem code : gen scrub = .seq setup (.whilenz 18 body) := rfl

/-- Form ISA counts including the final zero test. -/
def scrubCost (n : Nat) : Cost Res := mk (5 + 5*n) 0 n (2*n + 1) 0

private theorem cost (n : Nat) : scrubCost n =
    scost setup + (nsm n (brC + scost body + brC) + brC) := by
  apply cost_ext <;> simp [scrubCost, nsm_get, scost, bcost, brC, mk, setup, body] <;> omega

/-- The first `m` words have been erased, and nothing else has changed. -/
def Cleared (s t : MSt) (m : Nat) : Prop :=
  ∀ j, t.mem j = if s.regs 0 ≤ j ∧ j < s.regs 0 + m then 0 else s.mem j

def Preserved (s t : MSt) : Prop := ∀ i, i < 16 ∨ 19 < i → t.regs i = s.regs i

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
  have hb := h.bound
  constructor
  · omega
  · exact h.one
  · exact h.zero
  · simp [body, srun, execB, upd, h.one, h.left]
  · simp [body, srun, execB, upd, h.one, h.ptr]; omega
  · intro i hi
    simp [body, srun, execB, upd, show i ≠ 18 by omega, show i ≠ 19 by omega, h.frame i hi]
  · intro j
    simp only [body, srun, execB, upd, h.ptr, h.zero, h.mem j]
    repeat' split
    all_goals first | rfl | omega

theorem scrub_spec (s : MSt) :
    ∃ t, Eval (gen scrub) s t (scrubCost (s.regs 1)) ∧
      Cleared s t (s.regs 1) ∧ Preserved s t := by
  have init : Inv s (s.regs 1) (srun setup s) := by
    constructor
    · exact Nat.le_refl _
    · rfl
    · rfl
    · simp [setup, srun, execB, upd]
    · simp [setup, srun, execB, upd]
    · intro i hi
      simp [setup, srun, execB, upd, show i ≠ 16 by omega, show i ≠ 17 by omega,
        show i ≠ 18 by omega, show i ≠ 19 by omega]
    · intro j
      rw [ite_eq_right (by omega)]
      rfl
  obtain ⟨t, he, ht⟩ := while_exact (r := 18) (body := body) (c := scost body) (Inv s)
    (fun _ h => h.left) (fun _ _ h =>
      ⟨by rw [h.left]; omega, _, straight_eval body rfl _, advance h⟩) _ _ init
  rw [code, cost]
  exact ⟨t, .seq (straight_eval setup rfl _) he, ht.mem, ht.frame⟩

theorem scrub_isa (s : MSt) :
    ∃ t, Steps (compile (gen scrub)) 0 s (compile (gen scrub)).length t
      (scrubCost (s.regs 1)) ∧ Cleared s t (s.regs 1) ∧ Preserved s t := by
  obtain ⟨t, he, hm, hp⟩ := scrub_spec s
  exact ⟨t, sys_correct scrub he, hm, hp⟩

/-- Characterize any completed run, not just one witness. -/
theorem result {s t : MSt} {c : Cost Res} (he : Eval (gen scrub) s t c) :
    c = scrubCost (s.regs 1) ∧ Cleared s t (s.regs 1) ∧ Preserved s t := by
  obtain ⟨u, hu, hm, hp⟩ := scrub_spec s
  obtain ⟨rfl, rfl⟩ := Eval.det he hu
  exact ⟨rfl, hm, hp⟩

theorem full_clear {s t : MSt} {c : Cost Res} (he : Eval (gen scrub) s t c)
    (k : Nat) (hk : k < s.regs 1) : t.mem (s.regs 0 + k) = 0 := by
  rw [(result he).2.1, ite_eq_left (by omega)]

theorem isolation {s t : MSt} {c : Cost Res} (he : Eval (gen scrub) s t c)
    (j : Nat) (hj : j < s.regs 0 ∨ s.regs 0 + s.regs 1 ≤ j) : t.mem j = s.mem j := by
  rw [(result he).2.1, ite_eq_right (by omega)]

/-- Different private histories, even different incoming scratch values. Once
registers are reinitialized for reuse, any next Sys program sees the same state. -/
theorem reuse {a b x y : MSt} {c d : Cost Res}
    (ha : Eval (gen scrub) a x c) (hb : Eval (gen scrub) b y d)
    (base : a.regs 0 = b.regs 0) (len : a.regs 1 = b.regs 1)
    (outside : ∀ j, j < a.regs 0 ∨ a.regs 0 + a.regs 1 ≤ j → a.mem j = b.mem j) :
    c = d ∧ x.mem = y.mem ∧ ∀ (next : Sys Unit) regs t cost,
      Eval (gen next) ⟨regs, x.mem⟩ t cost ↔ Eval (gen next) ⟨regs, y.mem⟩ t cost := by
  have hm : x.mem = y.mem := by
    funext j
    rw [(result ha).2.1, (result hb).2.1, ← base, ← len]
    split
    · rfl
    · exact outside j (by omega)
  exact ⟨by rw [(result ha).1, (result hb).1, len], hm, by simp [hm]⟩

end FormLang.Sys.KScrub
