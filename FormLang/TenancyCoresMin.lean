import FormLang.TenancyCores

/-!
# Necessity of core scheduling and LLC coloring (all ownership maps, all pinnings)

* `coloring_necessary`: with per-core L1 flushes on entry (and no global flush), NI
  forces every two addresses of different tenants into different LLC sets, whatever
  the pinning. Per-core flushing cannot replace coloring.
* `core_sched_necessary`: without flushes, NI forces tenants that own addresses onto
  different cores (core scheduling), whatever the LLC coloring.
Together with `pinned_colored_ni` and `gang_ni` this pins down the zero-price designs.
-/

namespace FormLang.Tenancy.Cores

variable {Tn : Type} [DecidableEq Tn] (n : Nat) (own : Nat → Tn) (pin : Tn → Nat)

theorem coloring_necessary (h : NI n own pin true false) (x y : Nat) (hxy : own x ≠ own y) :
    x % n ≠ y % n := by
  intro hs
  have hne : x ≠ y := fun e => hxy (e ▸ rfl)
  have e := h (own y) [(own y, y), (own x, x), (own y, y)] s0
  simp [obs, purge, step, upd, hxy, hs, hne, Ne.symm hne] at e

theorem core_sched_necessary (h : NI n own pin false false) (x y : Nat) (hxy : own x ≠ own y) :
    pin (own x) ≠ pin (own y) := by
  intro hp
  have hne : x ≠ y := fun e => hxy (e ▸ rfl)
  have e := h (own y) [(own y, y), (own x, x), (own y, y)] s0
  simp [obs, purge, step, upd, hxy, hp, hne, Ne.symm hne] at e

end FormLang.Tenancy.Cores
