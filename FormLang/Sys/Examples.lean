import FormLang.Sys.Layout

/-!
# First `Sys` programs

* `copyN n`: compile-time unrolled copy. The Lean `for` disappears; the cost
  is computed by `simp_cost` and equals `6n` instructions, `n` loads, `n` stores.
* `bulkCopy`: runtime loop. For **every** `n` and every state with disjoint
  buffers: it terminates, copies exactly, and costs exactly
  `5 + n·7` instructions, `n` loads, `n` stores, `2n+1` branches, on the ISA.
* `snapshot`: the spec's snapshot written in `Sys` against a `Workspace`
  layout: marks the root page copy-on-write, fences once, returns the root.
  Exact cost for every state: 1 load, 1 store, 1 flush, 0 data copies.
-/

set_option linter.deprecated false

namespace FormLang.Sys.Examples
open FormLang.Isa FormLang.Sys

/-! ## Compile-time unrolling -/

def copyN (n : Nat) (dst src : Exp) : Sys Unit := do
  unroll n fun i => do
    let o ← imm i
    let s ← add src o
    let d ← add dst o
    store d (← load s)

example : costOf (copyN 4 (arg 0) (arg 1)) = mk 20 4 4 0 := by simp_cost
example : Straight (gen (copyN 4 (arg 0) (arg 1))) = true := rfl

/-! ## Runtime loop: bulk copy, exact for every `n` -/

/-- `dst = r0`, `src = r1`, `n = r2`. -/
def bulkCopy : Sys Unit := do
  let one ← imm 1
  let z ← imm 0
  let i ← add (arg 2) z
  let d ← add (arg 0) z
  let s ← add (arg 1) z
  whileNz i do
    let v ← load s
    store d v
    setAdd d d one
    setAdd s s one
    setSub i i one

def body : Stmt :=
  .seq (.seq (.seq (.seq (.basic (.ld 21 20)) (.basic (.st 19 21))) (.basic (.add 19 19 16)))
    (.basic (.add 20 20 16))) (.basic (.sub 18 18 16))

def prelude : Stmt :=
  .seq (.seq (.seq (.seq (.basic (.li 16 1)) (.basic (.li 17 0))) (.basic (.add 18 2 17)))
    (.basic (.add 19 0 17))) (.basic (.add 20 1 17))

/-- What the generator emits (checked by evaluation). -/
theorem bulkCopy_code : gen bulkCopy = .seq prelude (.whilenz 18 body) := rfl

def iterC : Cost Res := brC + scost body + brC

/-- Exact cost, closed form. -/
def bulkCost (n : Nat) : Cost Res := scost prelude + (nsm n iterC + brC)

theorem bulkCost_eq (n : Nat) : bulkCost n = mk (5 + 7 * n + 1) n n (2 * n + 1) 0 := by
  apply cost_ext <;> simp [bulkCost, iterC, nsm_get, scost, bcost, brC, mk, prelude, body] <;> omega

/-- Copied prefix: `[dst, dst + m)` holds `src`'s words, all else unchanged. -/
def Copied (m0 : Nat → Nat) (dst src m : Nat) (mem : Nat → Nat) : Prop :=
  ∀ j, mem j = if dst ≤ j ∧ j < dst + m then m0 (src + (j - dst)) else m0 j

def Inv (m0 : Nat → Nat) (dst src n : Nat) (k : Nat) (st : MSt) : Prop :=
  k ≤ n ∧ st.regs 16 = 1 ∧ st.regs 18 = k ∧ st.regs 19 = dst + (n - k) ∧
    st.regs 20 = src + (n - k) ∧ Copied m0 dst src (n - k) st.mem

theorem body_step (m0 : Nat → Nat) (dst src n k : Nat) (st : MSt)
    (hdis : src + n ≤ dst ∨ dst + n ≤ src) (h : Inv m0 dst src n (k + 1) st) :
    st.regs 18 ≠ 0 ∧ Inv m0 dst src n k (srun body st) := by
  obtain ⟨hk, h16, h18, h19, h20, hc⟩ := h
  refine ⟨by omega, by omega, ?_⟩
  simp only [srun, body, execB, upd]
  refine ⟨by simp [h16], by simp [h16, h18], by simp [h16, h19]; omega,
    by simp [h16, h20]; omega, ?_⟩
  intro j
  simp only [Copied] at hc
  simp only [hc, h19, h20]
  simp only [upd, hc]
  simp
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega)

/-- **Bulk copy, for every `n`.** With disjoint buffers, the loop terminates,
`[dst, dst+n)` ends up equal to `[src, src+n)`, everything else is unchanged,
and the cost is exactly `bulkCost n`. -/
theorem bulkCopy_spec (st : MSt) (hdis : st.regs 1 + st.regs 2 ≤ st.regs 0 ∨
      st.regs 0 + st.regs 2 ≤ st.regs 1) :
    ∃ st', Eval (gen bulkCopy) st st' (bulkCost (st.regs 2)) ∧
      ∀ j, st'.mem j = if st.regs 0 ≤ j ∧ j < st.regs 0 + st.regs 2
        then st.mem (st.regs 1 + (j - st.regs 0)) else st.mem j := by
  generalize hn : st.regs 2 = n at hdis ⊢
  generalize hd : st.regs 0 = dst at hdis ⊢
  generalize hs : st.regs 1 = src at hdis ⊢
  have hp := straight_eval prelude rfl st
  have h0 : Inv st.mem dst src n n (srun prelude st) := by
    simp only [Inv, srun, prelude, execB, upd]
    refine ⟨Nat.le_refl _, by simp, by simp [hn], by simp [hd], by simp [hs], ?_⟩
    intro j; simp; intro _ _; omega
  have hw := while_exact (r := 18) (body := body) (c := scost body) (Inv st.mem dst src n)
    (fun st h => by obtain ⟨_, _, h18, _⟩ := h; exact h18)
    (fun k st1 h => by
      obtain ⟨hnz, hi⟩ := body_step st.mem dst src n k st1 hdis h
      exact ⟨hnz, _, straight_eval body rfl _, hi⟩) n _ h0
  obtain ⟨st', hev, hinv⟩ := hw
  refine ⟨st', ?_, ?_⟩
  · rw [bulkCopy_code]; exact .seq hp hev
  · intro j; have := hinv.2.2.2.2.2 j; simpa using this

/-- The same statement, on the machine. -/
theorem bulkCopy_isa (st : MSt) (hdis : st.regs 1 + st.regs 2 ≤ st.regs 0 ∨
      st.regs 0 + st.regs 2 ≤ st.regs 1) :
    ∃ st', Steps (compile (gen bulkCopy)) 0 st (compile (gen bulkCopy)).length st'
      (mk (5 + 7 * st.regs 2 + 1) (st.regs 2) (st.regs 2) (2 * st.regs 2 + 1) 0) := by
  obtain ⟨st', h, _⟩ := bulkCopy_spec st hdis
  exact ⟨st', bulkCost_eq _ ▸ sys_correct _ h⟩

/-! ## Snapshot -/

def Workspace : Layout := ⟨[("root", 1), ("size", 1), ("gen", 1)]⟩

/-- Copy-on-write marker in a page-table entry. -/
def COW : Nat := 1

/-- `ws = r0`. Marks the root page COW, fences, leaves the root in `r16`. -/
def snapshot : Sys Exp := do
  let rp ← field Workspace (arg 0) "root"
  let root ← load rp
  let cow ← imm COW
  store root cow
  fence
  return root

example : Workspace.has "root" := by simp [Layout.has, Workspace]

theorem snapshot_cost : costOf snapshot = mk 4 1 1 0 1 := by simp_cost

def snapCode : Stmt :=
  .seq (.seq (.seq (.basic (.ld 16 0)) (.basic (.li 17 COW))) (.basic (.st 16 17))) (.basic .fence)

/-- `root` is at offset 0, so the field access emitted nothing. -/
theorem snapshot_code : gen snapshot = snapCode := rfl

/-- **Snapshot spec, every state.** The root's entry becomes `COW`, the result
register holds the root, no other memory word changes (no data copied), and
the ISA cost is exactly 4 instructions, 1 load, 1 store, 1 flush. -/
theorem snapshot_spec (st : MSt) :
    let st' := srun (gen snapshot) st
    let root := st.mem (st.regs 0)
    st'.mem root = COW ∧ st'.regs 16 = root ∧ (∀ j, j ≠ root → st'.mem j = st.mem j) ∧
    Steps (compile (gen snapshot)) 0 st (compile (gen snapshot)).length st' (mk 4 1 1 0 1) := by
  refine ⟨?_, ?_, ?_, snapshot_cost ▸ sys_straight snapshot rfl st⟩ <;>
    simp [snapshot_code, snapCode, srun, execB, upd]
  intro j hj; simp [hj]

end FormLang.Sys.Examples
