import FormLang.Sys.Exec

/-! Copy-on-write marking for the architecture example, not a bulk snapshot. -/
namespace FormLang.Sys.Examples
open Isa

/-- Copy-on-write marker in a page-table entry. -/
def COW : Nat := 1

def snapCode : Stmt :=
  .seq (.seq (.seq (.basic (.ld 16 0)) (.basic (.li 17 COW))) (.basic (.st 16 17))) (.basic .fence)

/-- The first word of the workspace (r0) contains the root address.
Mark that entry COW, fence, and leave the root in r16. -/
def snapshot : Stmt := snapCode

theorem snapshot_code : snapshot = snapCode := rfl

theorem snapshot_cost : scost snapshot = mk 4 1 1 0 1 := by simp_cost

/-- **Snapshot spec, every state.** The root's entry becomes `COW`, the result
register holds the root, no other memory word changes (no data copied), and
the ISA cost is exactly 4 instructions, 1 load, 1 store, 1 flush. -/
theorem snapshot_spec (st : MSt) :
    let st' := srun snapshot st
    let root := st.mem (st.regs 0)
    st'.mem root = COW ∧ st'.regs 16 = root ∧ (∀ j, j ≠ root → st'.mem j = st.mem j) ∧
    Steps (compile snapshot) 0 st (compile snapshot).length st' (mk 4 1 1 0 1) := by
  refine ⟨?_, ?_, ?_, snapshot_cost ▸ compile_run (straight_eval snapshot rfl st)⟩ <;>
    simp [snapshot_code, snapCode, srun, execB, upd]
  intro j hj; simp [hj]

end FormLang.Sys.Examples
