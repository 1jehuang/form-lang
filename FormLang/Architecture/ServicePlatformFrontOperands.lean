import FormLang.Architecture.ServicePlatformExitSample

namespace FormLang.Architecture.ServicePlatformFrontOperands
open Backend.X64 Backend.X64.Dispatch BootInterrupt

variable {x : XSt} {i : Bool}

/-- The stack and root checks use the current job read after all pushes.
The vector is preserved without classifying it. -/
theorem checks (inc : Incoming x i) :
    let y := save x
    let b := y.m.mem 0x101128
    b = BootPair.token i ∧ y.r RSP = b + 0x3f50 ∧ y.r RSP < 2^64 ∧
    y.m.mem (b+8) = y.m.cr3 ∧ y.m.mem (y.r RSP+120) = x.m.mem (x.r RSP) := by
  have s := save_correct inc
  generalize save x = y at s ⊢
  have job : y.m.mem 0x101128 = BootPair.token i := s.active
  dsimp only
  rw [job, s.sp]
  exact ⟨rfl, by cases i <;> decide, by cases i <;> decide, s.cr3, s.fields 0⟩

/-- Read permissions in the snapshots where the operands are consumed. -/
theorem hits (inc : Incoming x i) :
    let y := save x
    let b := y.m.mem 0x101128
    Low.Hit x.m (x.r RSP + 24) false ∧ Low.Hit y.m 0x101128 false ∧
    Low.Hit y.m (b + 8) false ∧ Low.Hit y.m (y.r RSP + 120) false := by
  have s := save_correct inc
  generalize save x = y at s ⊢
  have job : y.m.mem 0x101128 = BootPair.token i := s.active
  dsimp only
  rw [inc.sp, job, s.sp]
  refine ⟨(operand_hits inc).2.2 false 144 (by decide),
    same_page (s.resultPage false) (by decide) (by decide),
    same_page (s.jobs i false) ?_ ?_, same_page (s.stackPage false) ?_ ?_⟩ <;>
    cases i <;> decide

end FormLang.Architecture.ServicePlatformFrontOperands
