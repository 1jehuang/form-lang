import FormLang.Sys.KSnapshot

/-!
# Checked allocation and a composed fork program

`tAlloc` trusts the caller to have checked `hp + n ≤ limit`. `tAllocChk` does the
check itself, with truncating subtraction: `d = (hp + n) - limit` is `0` exactly when
the block fits. The flag is left in `r24` (`0` = success).

* `tAllocChk_ok`: if it fits, `r18 = old hp`, `hp` bumped by `n`, exactly one word
  changed, at exact cost `11 instr / 2 loads / 1 store / 1 branch`.
* `tAllocChk_fail`: if it does not fit, memory is untouched, `r24 ≠ 0`, cost
  `11 instr / 2 loads / 0 stores / 2 branches`.
* `tAllocChk_in_bounds`: on success the block lies in `[base, limit)`, unconditionally
  checked (no caller precondition beyond `base ≤ hp`).
* `forkProg`: checked alloc, then (on success) `r0 ← p`, `r1 ← base`, `r2 ← n` and
  `bulkCopy`. `forkProg_ok`: the child block equals the parent region word for word,
  the parent region is untouched, the new `hp` is recorded, nothing else outside the
  child block changes, at exact cost `alloc + setup + bulkCost n + brC`.
  `forkProg_fail`: on overflow, memory is untouched.
-/

set_option linter.deprecated false

namespace FormLang.Sys.KFork
open Isa Sys Examples Kernel

/-- Checked per-tenant bump allocation (record pointer in `r0`). -/
def tAllocChk (n : Nat) : Sys Exp := do
  let o ← imm 2
  let a ← add (arg 0) o
  let p ← load a
  let k ← imm n
  let q ← add p k
  let o1 ← imm 1
  let la ← add (arg 0) o1
  let lim ← load la
  let d ← sub q lim
  ifZero d (store a q) (pure ())
  return p

def pre (n : Nat) : Stmt :=
  .seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.basic (.li 16 2)) (.basic (.add 17 0 16)))
    (.basic (.ld 18 17))) (.basic (.li 19 n))) (.basic (.add 20 18 19))) (.basic (.li 21 1)))
    (.basic (.add 22 0 21))) (.basic (.ld 23 22))) (.basic (.sub 24 20 23))

theorem tAllocChk_code (n : Nat) :
    gen (tAllocChk n) = .seq (pre n) (.ifz 24 (.basic (.st 17 20)) (.asm [])) := rfl

theorem skip_eval (st : MSt) : Eval (.asm []) st st 0 := .asm .refl

/-- State after the straight prefix. -/
theorem pre_run (n : Nat) (st : MSt) :
    let s := srun (pre n) st
    s.mem = st.mem ∧ s.regs 0 = st.regs 0 ∧ s.regs 17 = st.regs 0 + 2 ∧
      s.regs 18 = st.mem (st.regs 0 + 2) ∧ s.regs 20 = st.mem (st.regs 0 + 2) + n ∧
      s.regs 24 = st.mem (st.regs 0 + 2) + n - st.mem (st.regs 0 + 1) := by
  simp [pre, srun, execB, upd]

theorem pre_cost (n : Nat) : scost (pre n) = mk 9 2 0 0 0 := by
  apply cost_ext <;> rfl

def okCost : Cost Res := mk 9 2 0 0 0 + (brC + mk 1 0 1 0 0)
def failCost : Cost Res := mk 9 2 0 0 0 + (brC + 0 + brC)

theorem okCost_eq : okCost = mk 11 2 1 1 0 := by apply cost_ext <;> rfl
theorem failCost_eq : failCost = mk 11 2 0 2 0 := by apply cost_ext <;> rfl

/-- **Success.** -/
theorem tAllocChk_ok (n : Nat) (st : MSt)
    (hfit : st.mem (st.regs 0 + 2) + n ≤ st.mem (st.regs 0 + 1)) :
    ∃ st', Eval (gen (tAllocChk n)) st st' okCost ∧
      st'.regs 24 = 0 ∧ st'.regs 0 = st.regs 0 ∧ st'.regs 18 = st.mem (st.regs 0 + 2) ∧
      st'.mem (st.regs 0 + 2) = st.mem (st.regs 0 + 2) + n ∧
      (∀ j, j ≠ st.regs 0 + 2 → st'.mem j = st.mem j) := by
  obtain ⟨hm, h0, h17, h18, h20, h24⟩ := pre_run n st
  have hz : (srun (pre n) st).regs 24 = 0 := by rw [h24]; omega
  refine ⟨execB (.st 17 20) (srun (pre n) st), ?_, ?_⟩
  · rw [tAllocChk_code, okCost, ← pre_cost]
    exact .seq (straight_eval _ rfl st) (.ifz_z hz .basic)
  · simp only [execB, upd]
    refine ⟨hz, h0, h18, by simp [h17, h20], fun j hj => ?_⟩
    simp [h17, hj, hm]

/-- **Failure.** Memory untouched, nonzero flag. -/
theorem tAllocChk_fail (n : Nat) (st : MSt)
    (hov : st.mem (st.regs 0 + 1) < st.mem (st.regs 0 + 2) + n) :
    ∃ st', Eval (gen (tAllocChk n)) st st' failCost ∧
      st'.regs 24 ≠ 0 ∧ st'.regs 0 = st.regs 0 ∧ st'.mem = st.mem := by
  obtain ⟨hm, h0, -, -, -, h24⟩ := pre_run n st
  have hnz : (srun (pre n) st).regs 24 ≠ 0 := by rw [h24]; omega
  refine ⟨srun (pre n) st, ?_, hnz, h0, hm⟩
  rw [tAllocChk_code, failCost, ← pre_cost]
  exact .seq (straight_eval _ rfl st) (.ifz_nz hnz (skip_eval _))

/-- **Bounds, enforced by the code.** Whenever the flag reports success, the returned
block lies in the tenant's region and `base`, `limit` are unchanged. -/
theorem tAllocChk_in_bounds (n : Nat) (st st' : MSt) (c : Cost Res)
    (hb : st.mem (st.regs 0) ≤ st.mem (st.regs 0 + 2))
    (he : Eval (gen (tAllocChk n)) st st' c) (hok : st'.regs 24 = 0) :
    st.mem (st.regs 0) ≤ st'.regs 18 ∧ st'.regs 18 + n ≤ st.mem (st.regs 0 + 1) ∧
      st'.mem (st.regs 0) = st.mem (st.regs 0) ∧ st'.mem (st.regs 0 + 1) = st.mem (st.regs 0 + 1) := by
  by_cases hfit : st.mem (st.regs 0 + 2) + n ≤ st.mem (st.regs 0 + 1)
  · obtain ⟨s2, he2, -, -, h18, -, hm⟩ := tAllocChk_ok n st hfit
    obtain ⟨rfl, -⟩ := Eval.det he he2
    exact ⟨h18 ▸ hb, h18 ▸ hfit, hm _ (by omega), hm _ (by omega)⟩
  · obtain ⟨s2, he2, hnz, -⟩ := tAllocChk_fail n st (by omega)
    obtain ⟨rfl, -⟩ := Eval.det he he2
    exact absurd hok hnz

/-! ## Fork = checked alloc + copy -/

/-- `r1 ← mem[r0]` (parent base), `r2 ← n`, `r0 ← r18` (child block). -/
def setup (n : Nat) : Stmt :=
  .seq (.seq (.seq (.basic (.ld 1 0)) (.basic (.li 2 n))) (.basic (.li 25 0))) (.basic (.add 0 18 25))

def forkProg (n : Nat) : Stmt :=
  .seq (gen (tAllocChk n)) (.ifz 24 (.seq (setup n) (gen bulkCopy)) (.asm []))

def setupCost : Cost Res := mk 4 1 0 0 0

/-- **Fork succeeds.** Parent region `[b, b+n)` with `b = base` lies below the
child block (`b + n ≤ hp`, as when the parent has already allocated its region). -/
theorem forkProg_ok (n : Nat) (st : MSt)
    (hfit : st.mem (st.regs 0 + 2) + n ≤ st.mem (st.regs 0 + 1))
    (hpar : st.mem (st.regs 0) + n ≤ st.mem (st.regs 0 + 2))
    (hlay : st.regs 0 + 2 < st.mem (st.regs 0)) :
    ∀ r b p, r = st.regs 0 → b = st.mem r → p = st.mem (r + 2) →
    ∃ st', Eval (forkProg n) st st' (okCost + (brC + (setupCost + bulkCost n))) ∧
      (∀ k, k < n → st'.mem (p + k) = st'.mem (b + k)) ∧
      (∀ k, k < n → st'.mem (b + k) = st.mem (b + k)) ∧
      st'.mem (r + 2) = p + n ∧
      (∀ j, j ≠ r + 2 → ¬ (p ≤ j ∧ j < p + n) → st'.mem j = st.mem j) := by
  intro r b p hr hb hp
  subst hr
  obtain ⟨s1, he1, h24, h0, h18, hhp, hm1⟩ := tAllocChk_ok n st hfit
  let s2 := srun (setup n) s1
  have hs2 : s2.mem = s1.mem ∧ s2.regs 0 = p ∧ s2.regs 1 = b ∧ s2.regs 2 = n := by
    simp [s2, setup, srun, execB, upd, h0, h18, hb, hp]
    exact hm1 _ (by omega)
  obtain ⟨hm2, g0, g1, g2⟩ := hs2
  obtain ⟨s3, he3, hc, hpr, ho⟩ := KSnapshot.fork_spec s2 p b n g0 g1 g2 (by omega)
  have hsc : scost (setup n) = setupCost := by apply cost_ext <;> rfl
  refine ⟨s3, .seq he1 (.ifz_z h24 (.seq (hsc ▸ straight_eval _ rfl s1) he3)), hc, ?_, ?_, ?_⟩
  · intro k hk; rw [hpr k hk, hm2]
    exact hm1 _ (by omega)
  · rw [ho _ (by omega), hm2, hhp, hp]
  · intro j hj hjp; rw [ho _ hjp, hm2, hm1 _ hj]

/-- **Fork fails cleanly.** On overflow, memory is untouched. -/
theorem forkProg_fail (n : Nat) (st : MSt)
    (hov : st.mem (st.regs 0 + 1) < st.mem (st.regs 0 + 2) + n) :
    ∃ st', Eval (forkProg n) st st' (failCost + (brC + 0 + brC)) ∧ st'.mem = st.mem := by
  obtain ⟨s1, he1, hnz, -, hm⟩ := tAllocChk_fail n st hov
  exact ⟨s1, .seq he1 (.ifz_nz hnz (skip_eval _)), hm⟩

end FormLang.Sys.KFork
