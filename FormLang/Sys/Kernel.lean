import FormLang.Sys.Alloc

/-!
# A tiny multi-tenant kernel in `Sys`: tenant table, per-tenant allocator, scheduler

Everything is ordinary straight-line `Sys` code, so every operation has an
exact, state-independent ISA cost (proven via `sys_straight`).

Layout. The tenant table starts at `TT`; tenant `i`'s record is the 4 words at
`rec i = TT + 4 i`:

| offset | field  |
|--------|--------|
| 0      | base   |
| 1      | limit  |
| 2      | hp     |
| 3      | next   |  (address of the next record, for round-robin)

The current tenant's record address lives at word `CUR` (below the table).

* `tAlloc_spec`: per-tenant bump allocation, 6 instr / 1 load / 1 store, returns
  the old `hp`, bumps it by `n`, changes exactly one word.
* `tAlloc_isolated`: no other tenant's record and not `CUR` is touched.
* `tAlloc_in_bounds`: if `hp + n ≤ limit` the returned block lies in `[base, limit)`
  given the record invariant `base ≤ hp`.
* `yield_spec`: the scheduler step, 6 instr / 2 loads / 1 store, `CUR ← cur.next`.
* `yield_ring`, `yieldN_ring`, `yield_fair`: on a well-formed ring of `N` tenants,
  `k` yields from tenant `i` run tenant `(i + k) % N`, so every tenant is
  scheduled within `N` yields, and the table stays well-formed.
-/

set_option linter.deprecated false

namespace FormLang.Sys.Kernel
open Isa Sys

/-- Current tenant pointer. -/
def CUR : Nat := 60
/-- Tenant table base. -/
def TT : Nat := 64
/-- Record address of tenant `i`. -/
def rec (i : Nat) : Nat := TT + 4 * i

/-! ## Per-tenant allocator (record pointer in `r0`) -/

def tAlloc (n : Nat) : Sys Exp := do
  let o ← imm 2
  let a ← add (arg 0) o
  let p ← load a
  let k ← imm n
  let q ← add p k
  store a q
  return p

theorem tAlloc_cost (n : Nat) : costOf (tAlloc n) = mk 6 1 1 0 0 := by simp_cost

def tAllocCode (n : Nat) : Stmt :=
  .seq (.seq (.seq (.seq (.seq (.basic (.li 16 2)) (.basic (.add 17 0 16))) (.basic (.ld 18 17)))
    (.basic (.li 19 n))) (.basic (.add 20 18 19))) (.basic (.st 17 20))

theorem tAlloc_code (n : Nat) : gen (tAlloc n) = tAllocCode n := rfl

/-- **Allocator spec, every state.** -/
theorem tAlloc_spec (n : Nat) (st : MSt) :
    let st' := srun (gen (tAlloc n)) st
    let hpA := st.regs 0 + 2
    st'.regs 18 = st.mem hpA ∧ st'.mem hpA = st.mem hpA + n ∧
      (∀ j, j ≠ hpA → st'.mem j = st.mem j) ∧
      Steps (compile (gen (tAlloc n))) 0 st (compile (gen (tAlloc n))).length st' (mk 6 1 1 0 0) := by
  refine ⟨?_, ?_, ?_, tAlloc_cost n ▸ sys_straight (tAlloc n) rfl st⟩ <;>
    simp [tAlloc_code, tAllocCode, srun, execB, upd]
  intro j hj; simp [hj]

/-- **Isolation.** Allocating for tenant `i` leaves every field of every other
tenant's record, and `CUR`, unchanged. -/
theorem tAlloc_isolated (n i : Nat) (st : MSt) (hr : st.regs 0 = rec i) :
    let st' := srun (gen (tAlloc n)) st
    st'.mem CUR = st.mem CUR ∧ ∀ j f, j ≠ i → f < 4 → st'.mem (rec j + f) = st.mem (rec j + f) := by
  obtain ⟨_, _, h, _⟩ := tAlloc_spec n st
  refine ⟨h _ (by simp [hr, rec, CUR, TT]; omega), fun j f hj hf => h _ ?_⟩
  simp only [hr, rec]; omega

/-- **Bounds.** Under `base ≤ hp` and `hp + n ≤ limit`, the block `[p, p+n)`
returned lies inside the tenant's region `[base, limit)`. -/
theorem tAlloc_in_bounds (n : Nat) (st : MSt)
    (hb : st.mem (st.regs 0) ≤ st.mem (st.regs 0 + 2))
    (hl : st.mem (st.regs 0 + 2) + n ≤ st.mem (st.regs 0 + 1)) :
    let st' := srun (gen (tAlloc n)) st
    st.mem (st.regs 0) ≤ st'.regs 18 ∧ st'.regs 18 + n ≤ st.mem (st.regs 0 + 1) ∧
      st'.mem (st.regs 0) = st.mem (st.regs 0) ∧ st'.mem (st.regs 0 + 1) = st.mem (st.regs 0 + 1) := by
  obtain ⟨h18, _, h, _⟩ := tAlloc_spec n st
  exact ⟨h18 ▸ hb, h18 ▸ hl, h _ (by omega), h _ (by omega)⟩

/-! ## Scheduler: round-robin through `next` pointers -/

def yield : Sys Exp := do
  let c0 ← imm CUR
  let c ← load c0
  let o ← imm 3
  let a ← add c o
  let nx ← load a
  store c0 nx
  return nx

theorem yield_cost : costOf yield = mk 6 2 1 0 0 := by simp_cost

def yieldCode : Stmt :=
  .seq (.seq (.seq (.seq (.seq (.basic (.li 16 CUR)) (.basic (.ld 17 16))) (.basic (.li 18 3)))
    (.basic (.add 19 17 18))) (.basic (.ld 20 19))) (.basic (.st 16 20))

theorem yield_code : gen yield = yieldCode := rfl

/-- **Scheduler spec, every state.** -/
theorem yield_spec (st : MSt) :
    let st' := srun (gen yield) st
    st'.mem CUR = st.mem (st.mem CUR + 3) ∧ st'.regs 20 = st.mem (st.mem CUR + 3) ∧
      (∀ j, j ≠ CUR → st'.mem j = st.mem j) ∧
      Steps (compile (gen yield)) 0 st (compile (gen yield)).length st' (mk 6 2 1 0 0) := by
  refine ⟨?_, ?_, ?_, yield_cost ▸ sys_straight yield rfl st⟩ <;>
    simp [yield_code, yieldCode, srun, execB, upd, CUR]
  intro j hj; simp [hj]

/-- Well-formed ring of `N` tenants: each record's `next` points at the next one. -/
def Ring (N : Nat) (mem : Nat → Nat) : Prop := ∀ i, i < N → mem (rec i + 3) = rec ((i + 1) % N)

theorem yield_ring (N i : Nat) (st : MSt) (hR : Ring N st.mem) (hi : i < N)
    (hc : st.mem CUR = rec i) :
    let st' := srun (gen yield) st
    st'.mem CUR = rec ((i + 1) % N) ∧ Ring N st'.mem := by
  obtain ⟨h1, _, h3, _⟩ := yield_spec st
  refine ⟨by rw [h1, hc, hR i hi], fun j hj => ?_⟩
  rw [h3 _ (by simp [rec, CUR, TT]; omega)]; exact hR j hj

/-- `k` scheduler steps. -/
def yieldN : Nat → MSt → MSt
  | 0, st => st
  | k + 1, st => yieldN k (srun (gen yield) st)

theorem yieldN_ring (N : Nat) (hN : 0 < N) : ∀ k i (st : MSt), Ring N st.mem → i < N →
    st.mem CUR = rec i → (yieldN k st).mem CUR = rec ((i + k) % N) ∧ Ring N (yieldN k st).mem
  | 0, i, st, hR, hi, hc => by simp [yieldN, Nat.mod_eq_of_lt hi, hc, hR]
  | k + 1, i, st, hR, hi, hc => by
    obtain ⟨h1, h2⟩ := yield_ring N i st hR hi hc
    have := yieldN_ring N hN k ((i + 1) % N) _ h2 (Nat.mod_lt _ hN) h1
    simp only [yieldN]; rw [Nat.mod_add_mod, Nat.add_right_comm, Nat.add_assoc] at this
    simpa [Nat.add_comm 1 k, Nat.add_assoc] using this

/-- **Fairness.** From any tenant, every tenant `j < N` runs within `N` yields. -/
theorem yield_fair (N i j : Nat) (st : MSt) (hR : Ring N st.mem) (hi : i < N) (hj : j < N)
    (hc : st.mem CUR = rec i) : ∃ k, k < N ∧ (yieldN k st).mem CUR = rec j := by
  refine ⟨(j + N - i) % N, Nat.mod_lt _ (by omega), ?_⟩
  rw [(yieldN_ring N (by omega) _ i st hR hi hc).1]
  congr 1
  rw [Nat.add_mod_mod, show i + (j + N - i) = j + N * 1 by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hj]

end FormLang.Sys.Kernel
