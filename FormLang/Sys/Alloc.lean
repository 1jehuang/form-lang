import FormLang.Sys.Examples

/-!
# Allocation in `Sys`: a bump allocator with exact cost and disjointness

There is no garbage collector and no hidden allocation in `Sys`: allocation is
ordinary `Sys` code. The heap pointer lives in memory word `HP`.

* `alloc_cost`: every allocation costs exactly 5 instructions, 1 load, 1 store,
  whatever its size (O(1), proven, not estimated).
* `alloc_spec`: returns the old heap pointer, bumps it by `n`, touches no other
  memory word.
* `two_allocs_disjoint`: consecutive allocations return disjoint regions.
-/

set_option linter.deprecated false

namespace FormLang.Sys.Alloc
open Isa Sys

/-- Address of the heap pointer. -/
def HP : Nat := 8

/-- Bump-allocate `n` words. -/
def alloc (n : Nat) : Sys Exp := do
  let hpA ← imm HP
  let p ← load hpA
  let k ← imm n
  let q ← add p k
  store hpA q
  return p

theorem alloc_cost (n : Nat) : costOf (alloc n) = mk 5 1 1 0 0 := by simp_cost

def allocCode (n : Nat) : Stmt :=
  .seq (.seq (.seq (.seq (.basic (.li 16 HP)) (.basic (.ld 17 16))) (.basic (.li 18 n)))
    (.basic (.add 19 17 18))) (.basic (.st 16 19))

theorem alloc_code (n : Nat) : gen (alloc n) = allocCode n := rfl

/-- **Allocation spec, every state.** Result register 17 holds the old heap
pointer, the heap pointer advances by exactly `n`, nothing else in memory
changes, and the machine cost is exactly `mk 5 1 1 0 0`. -/
theorem alloc_spec (n : Nat) (st : MSt) :
    let st' := srun (gen (alloc n)) st
    st'.regs 17 = st.mem HP ∧ st'.mem HP = st.mem HP + n ∧ (∀ j, j ≠ HP → st'.mem j = st.mem j) ∧
    Steps (compile (gen (alloc n))) 0 st (compile (gen (alloc n))).length st' (mk 5 1 1 0 0) := by
  refine ⟨?_, ?_, ?_, alloc_cost n ▸ sys_straight (alloc n) rfl st⟩ <;>
    simp [alloc_code, allocCode, srun, execB, upd, HP]
  intro j hj; simp [hj]

/-- Two allocations in a row. -/
def twoAllocs (n m : Nat) : Sys (Exp × Exp) := do
  let a ← alloc n
  let b ← alloc m
  return (a, b)

theorem twoAllocs_regs (n m : Nat) : (twoAllocs n m).run' ⟨16, .asm []⟩ = (⟨17⟩, ⟨21⟩) := rfl

theorem twoAllocs_cost (n m : Nat) : costOf (twoAllocs n m) = mk 10 2 2 0 0 := by simp_cost

def twoCode (n m : Nat) : Stmt :=
  .seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.basic (.li 16 HP)) (.basic (.ld 17 16)))
    (.basic (.li 18 n))) (.basic (.add 19 17 18))) (.basic (.st 16 19)))
    (.basic (.li 20 HP))) (.basic (.ld 21 20))) (.basic (.li 22 m))) (.basic (.add 23 21 22)))
    (.basic (.st 20 23))

/-- **Disjointness.** The two returned regions `[a, a+n)` and `[b, b+m)` do not
overlap, and the heap pointer ends at `a + n + m`. -/
theorem two_allocs_disjoint (n m : Nat) (st : MSt) :
    let st' := srun (gen (twoAllocs n m)) st
    st'.regs 17 = st.mem HP ∧ st'.regs 21 = st.mem HP + n ∧ st'.mem HP = st.mem HP + n + m ∧
    (∀ x, st'.regs 17 ≤ x → x < st'.regs 17 + n → ¬ (st'.regs 21 ≤ x ∧ x < st'.regs 21 + m)) := by
  have hc : gen (twoAllocs n m) = twoCode n m := rfl
  have h17 : (srun (gen (twoAllocs n m)) st).regs 17 = st.mem HP := by
    simp [hc, twoCode, srun, execB, upd, HP]
  have h21 : (srun (gen (twoAllocs n m)) st).regs 21 = st.mem HP + n := by
    simp [hc, twoCode, srun, execB, upd, HP]
  have hHP : (srun (gen (twoAllocs n m)) st).mem HP = st.mem HP + n + m := by
    simp [hc, twoCode, srun, execB, upd, HP]
  refine ⟨h17, h21, hHP, ?_⟩
  intro x h1 h2 ⟨h3, _⟩; rw [h17] at h1 h2; rw [h21] at h3; omega

end FormLang.Sys.Alloc
