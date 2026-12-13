import FormLang.Backend.X64Scrub

/-!
A fixed even-length competitor for KScrub. The pair count is staged, not
read from r1. Compare at r1 = 2*pairs. No change to the installed reset.
-/
namespace FormLang.Sys.KScrub.Plans
open Isa Sys ByteMem Backend.X64

/-- Two consecutive store/increment steps share one decrement and back edge. -/
def paired (pairs : Nat) : Sys Unit := do
  let one ← imm 1
  let zero ← imm 0
  let left ← imm pairs
  let p ← add (arg 0) zero
  whileNz left do
    store p zero
    setAdd p p one
    store p zero
    setAdd p p one
    setSub left left one

private def setup (n : Nat) : Stmt :=
  .seq (.seq (.seq (.basic (.li 16 1)) (.basic (.li 17 0))) (.basic (.li 18 n)))
    (.basic (.add 19 0 17))
private def step : Stmt := .seq (.basic (.st 19 17)) (.basic (.add 19 19 16))
private def body : Stmt :=
  .seq (.seq (.seq step (.basic (.st 19 17))) (.basic (.add 19 19 16)))
    (.basic (.sub 18 18 16))
private theorem code (n : Nat) : gen (paired n) = .seq (setup n) (.whilenz 18 body) := rfl

def pairedCost (n : Nat) : Cost Res := mk (5 + 7*n) 0 (2*n) (2*n + 1) 0

private theorem cost (n : Nat) : pairedCost n =
    scost (setup n) + (nsm n (brC + scost body + brC) + brC) := by
  apply cost_ext <;> simp [pairedCost, nsm_get, scost, bcost, brC, mk, setup, body, step] <;> omega

private structure Inv (s : MSt) (n k : Nat) (t : MSt) : Prop where
  bound : k ≤ n
  one : t.regs 16 = 1
  zero : t.regs 17 = 0
  left : t.regs 18 = k
  ptr : t.regs 19 = s.regs 0 + 2*(n-k)
  frame : Preserved s t
  mem : Cleared s t (2*(n-k))

private theorem advance {s t : MSt} {n k : Nat} (h : Inv s n (k+1) t) :
    Inv s n k (srun body t) := by
  have hb := h.bound
  constructor
  · omega
  · exact h.one
  · exact h.zero
  · simp [body, step, srun, execB, upd, h.one, h.left]
  · simp [body, step, srun, execB, upd, h.one, h.ptr]; omega
  · intro i hi
    simp [body, step, srun, execB, upd, show i ≠ 18 by omega, show i ≠ 19 by omega, h.frame i hi]
  · intro j
    simp [body, step, srun, execB, upd, h.ptr, h.one, h.zero, h.mem j]
    repeat' split
    all_goals first | rfl | omega

private theorem guarded (s : MSt) (n : Nat) {g : Basic → MSt → Prop}
    (init : GOk g (setup n) s) (safe : ∀ k t, Inv s n (k+1) t → GOk g body t) :
    ∃ u, GEval g (gen (paired n)) s u (pairedCost n) ∧ Cleared s u (2*n) ∧ Preserved s u := by
  have start : Inv s n n (srun (setup n) s) := by
    constructor
    · exact Nat.le_refl _
    · rfl
    · rfl
    · rfl
    · simp [setup, srun, execB, upd]
    · intro i hi
      simp [setup, srun, execB, upd, show i ≠ 16 by omega, show i ≠ 17 by omega,
        show i ≠ 18 by omega, show i ≠ 19 by omega]
    · intro j
      rw [ite_eq_right (by omega)]
      rfl
  obtain ⟨u, he, hu⟩ := gwhile_exact (g := g) (r := 18) (body := body) (c := scost body)
    (Inv s n) (fun _ h => h.left) (fun k t h =>
      ⟨by rw [h.left]; omega, _, gstraight _ _ (safe k t h), advance h⟩) _ _ start
  rw [code, cost]
  exact ⟨u, .seq (gstraight _ _ init) he, hu.mem, hu.frame⟩

theorem paired_spec (s : MSt) (n : Nat) :
    ∃ u, Eval (gen (paired n)) s u (pairedCost n) ∧ Cleared s u (2*n) ∧ Preserved s u := by
  obtain ⟨u, he, hm, hf⟩ := guarded s n (g := fun _ _ => True)
    (by simp [GOk, setup]) (by intros; simp [GOk, body, step])
  exact ⟨u, he.eval, hm, hf⟩

/-- Arbitrary completed runs on the same input agree on the entire memory. -/
theorem equivalent {s t u : MSt} {n : Nat} {c d : Cost Res} (len : s.regs 1 = 2*n)
    (old : Eval (gen scrub) s t c) (new : Eval (gen (paired n)) s u d) :
    t.mem = u.mem ∧ Preserved s u ∧ c = scrubCost (2*n) ∧ d = pairedCost n := by
  obtain ⟨v, hv, hm, hf⟩ := paired_spec s n
  obtain ⟨rfl, rfl⟩ := Eval.det new hv
  obtain ⟨hc, ht, _⟩ := result old
  rw [len] at ht hc
  exact ⟨funext fun j => (ht j).trans (hm j).symm, hf, hc, rfl⟩
