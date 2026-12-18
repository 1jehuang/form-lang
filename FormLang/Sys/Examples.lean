import FormLang.Sys.Layout
import FormLang.Sys.BulkCopy

/-!
# First `Sys` programs

* `copyN n`: compile-time unrolled copy. The Lean `for` disappears; the cost
  is computed by `simp_cost` and equals `5n` instructions, `n` loads, `n` stores.
* `bulkCopy` (imported from `Sys.BulkCopy`): direct runtime loop. For **every** `n` and every state with disjoint
  buffers: it terminates, copies exactly, and costs exactly
  `6 + n·7` instructions, `n` loads, `n` stores, `2n+1` branches, on the ISA.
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
