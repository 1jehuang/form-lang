import FormLang.Sys.Layout
import FormLang.Sys.BulkCopy
import FormLang.Sys.RootMark

/-!
# First `Sys` programs

* `copyN n`: compile-time unrolled copy. The Lean recursion disappears; the cost
  is computed by `simp_cost` and equals `5n` instructions, `n` loads, `n` stores.
* `bulkCopy` (imported from `Sys.BulkCopy`): direct runtime loop. For **every** `n` and every state with disjoint
  buffers: it terminates, copies exactly, and costs exactly
  `6 + n·7` instructions, `n` loads, `n` stores, `2n+1` branches, on the ISA.
* `snapshot`: the snapshot statement from `Sys.RootMark` for a `Workspace`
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

example : Workspace.has "root" := by simp [Layout.has, Workspace]

/-- Field addressing contributes no instructions before the load in RootMark. -/
theorem root_offset : Workspace.offset "root" = 0 ∧
    gen (field Workspace (arg 0) "root") = .skip := ⟨rfl, rfl⟩

end FormLang.Sys.Examples
