import FormLang.Sys.Kernel

/-!
# Snapshots for kernel tenants: freeze, thaw, fork

All three are the runtime `bulkCopy` loop from `Sys.Examples`, so each is exact
for **every** length `n` at `bulkCost n = (6 + 7n) instr, n loads, n stores, 2n+1 branches`
on the ISA.

Register convention for `bulkCopy`: `r0 = dst`, `r1 = src`, `r2 = n`.

* `freeze_spec`: the snapshot area `[s, s+n)` receives the region `[b, b+n)`,
  every other word (including the region itself) is unchanged.
* `freeze_thaw`: after freezing, the tenant may scribble anything inside its
  own region; thawing restores memory exactly to the pre-freeze state on every
  word outside the snapshot area.
* `fork_spec`: copying into a fresh block `p` (e.g. from `tAlloc`, with
  `p ≥ b + n`) yields a child equal to the parent word for word, while the
  parent region is untouched.
-/

set_option linter.deprecated false

namespace FormLang.Sys.KSnapshot
open Isa Sys Examples

/-- Freeze, thaw and fork all run this code with different register setups. -/
abbrev freeze := bulkCopy
abbrev thaw := bulkCopy
abbrev fork := bulkCopy

def Disj (b s n : Nat) : Prop := b + n ≤ s ∨ s + n ≤ b

/-- **Freeze.** `r0 = s` (snapshot), `r1 = b` (region), `r2 = n`. -/
theorem freeze_spec (st : MSt) (s b n : Nat) (h0 : st.regs 0 = s) (h1 : st.regs 1 = b)
    (h2 : st.regs 2 = n) (hd : Disj b s n) :
    ∃ st', Eval (gen freeze) st st' (bulkCost n) ∧
      (∀ k, k < n → st'.mem (s + k) = st.mem (b + k)) ∧
      (∀ j, ¬ (s ≤ j ∧ j < s + n) → st'.mem j = st.mem j) := by
  obtain ⟨st', he, hm⟩ := bulkCopy_spec st (by rw [h0, h1, h2]; unfold Disj at hd; omega)
  rw [h0, h1, h2] at hm
  refine ⟨st', h2 ▸ he, fun k hk => ?_, fun j hj => ?_⟩
  · rw [hm]; simp [show s ≤ s + k ∧ s + k < s + n by omega]
  · rw [hm, if_neg hj]

/-- Freeze, on the ISA, with exact cost. -/
theorem freeze_isa (st : MSt) (hd : Disj (st.regs 1) (st.regs 0) (st.regs 2)) :
    ∃ st', Steps (compile (gen freeze)) 0 st (compile (gen freeze)).length st'
      (mk (5 + 7 * st.regs 2 + 1) (st.regs 2) (st.regs 2) (2 * st.regs 2 + 1) 0) :=
  bulkCopy_isa st (by unfold Disj at hd; omega)

/-- **Freeze then thaw is the identity off the snapshot area.** `st0` freezes
into `st1`; the tenant then runs, changing only its region `[b, b+n)`, giving
`st2` (whose registers are set up for thaw: `r0 = b`, `r1 = s`, `r2 = n`).
Thawing gives `st3`, which equals `st0` on every word outside `[s, s+n)`. -/
theorem freeze_thaw (st0 st1 st2 : MSt) (s b n : Nat) (c : Cost Res) (hd : Disj b s n)
    (hf : Eval (gen freeze) st0 st1 c) (h0 : st0.regs 0 = s) (h1 : st0.regs 1 = b)
    (h2 : st0.regs 2 = n)
    (hrun : ∀ j, ¬ (b ≤ j ∧ j < b + n) → st2.mem j = st1.mem j)
    (g0 : st2.regs 0 = b) (g1 : st2.regs 1 = s) (g2 : st2.regs 2 = n) :
    ∃ st3, Eval (gen thaw) st2 st3 (bulkCost n) ∧
      ∀ j, ¬ (s ≤ j ∧ j < s + n) → st3.mem j = st0.mem j := by
  -- the freeze result is determined: reuse `bulkCopy_spec` and determinism of `Eval`
  obtain ⟨st1', he1, hm1⟩ := bulkCopy_spec st0 (by rw [h0, h1, h2]; unfold Disj at hd; omega)
  have heq : st1 = st1' := (Eval.det hf he1).1
  subst heq
  rw [h0, h1, h2] at hm1
  obtain ⟨st3, he3, hm3⟩ := bulkCopy_spec st2 (by rw [g0, g1, g2]; unfold Disj at hd; omega)
  rw [g0, g1, g2] at hm3
  refine ⟨st3, g2 ▸ he3, fun j hj => ?_⟩
  unfold Disj at hd
  rw [hm3]
  split
  · rename_i hb
    rw [hrun _ (by omega), hm1, if_pos (by omega)]
    congr 1; omega
  · rename_i hb
    rw [hrun _ hb, hm1, if_neg hj]

/-- **Fork.** `r0 = p` (fresh child block), `r1 = b` (parent), `r2 = n`, with the
child block above the parent region (as `tAlloc` guarantees when `hp ≥ b + n`). -/
theorem fork_spec (st : MSt) (p b n : Nat) (h0 : st.regs 0 = p) (h1 : st.regs 1 = b)
    (h2 : st.regs 2 = n) (hp : b + n ≤ p) :
    ∃ st', Eval (gen fork) st st' (bulkCost n) ∧
      (∀ k, k < n → st'.mem (p + k) = st'.mem (b + k)) ∧
      (∀ k, k < n → st'.mem (b + k) = st.mem (b + k)) ∧
      (∀ j, ¬ (p ≤ j ∧ j < p + n) → st'.mem j = st.mem j) := by
  obtain ⟨st', he, hc, ho⟩ := freeze_spec st p b n h0 h1 h2 (Or.inl hp)
  have hpar : ∀ k, k < n → st'.mem (b + k) = st.mem (b + k) := fun k hk => ho _ (by omega)
  exact ⟨st', he, fun k hk => by rw [hc k hk, hpar k hk], hpar, ho⟩

end FormLang.Sys.KSnapshot
