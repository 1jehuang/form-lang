import FormLang.Stage2.ProofBudgetMemory
import FormLang.Stage2.ProofHostArena

/-! Choose the canonical host entry with the same clear logical homes as
an actual nested launcher. Installing the whole arena leaves those homes
and the existing return word untouched. This is a representation witness,
not an assumption about any caller's initial register values. -/
namespace FormLang.Stage2.ProofGate.Port
open SimdGuest.Host.Witness (window initial entry)
open ProofDriver (RAM)

theorem representable_fresh {dirty : RAM} (fits : HostPort.Bounded dirty) :
    ∃ x, Frame window x dirty ∧ ∀ i, i ≤ 26 → (HostPort.view window x).regs i = 0 := by
  let mem := ProofDriver.Budget.memory dirty
  let ev : HostPort.Event := ⟨0,(HostPort.view window (initial mem)).mem,dirty⟩
  obtain ⟨x,load⟩ := (HostPort.Effect.exists_iff window (initial mem) ev).mpr fits
  have ready := entry mem
  refine ⟨x,⟨stack_mapped,?_,load.ram⟩,fun i hi =>
    (load.bank hi).trans (ProofDriver.Budget.fresh dirty i hi)⟩
  refine ⟨?_,?_,?_,?_,load.df,load.outer.trans ready.ret⟩
  · rw [load.sp]; exact ready.sp
  · rw [load.keep .rbp (by simp [HostPort.Live])]; exact ready.bp
  · rw [load.keep .r15 (by simp [HostPort.Live])]; exact ready.base
  · rw [load.keep .r14 (by simp [HostPort.Live])]; exact ready.limit

end FormLang.Stage2.ProofGate.Port
