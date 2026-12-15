import FormLang.Architecture.ServicePlatformInvokeStep

namespace FormLang.Architecture.ServicePlatformInvokeQuiet
open Backend.X64 BootByteWalk ServicePlatformInvokeStep

/-- Instructions with no data or stack access. -/
def plain : XInstr → Bool
  | .push .. | .pop .. | .ret | .st .. | .stn .. | .ldz .. | .ld .. => false
  | _ => true

theorem quiet {i x m t} (h : Live x m t) (ok : plain i) : Effect i x m t := by
  refine ⟨m, ?_, ?_, fun _ _ => rfl⟩
  · cases i <;> first | rfl | contradiction
  · cases i <;> simp only [plain, Bool.false_eq_true, exec1, x86_add, x86_mov] at ok ⊢
    all_goals try contradiction
    all_goals try split
    all_goals exact ⟨h.tables, h.marks, h.text, h.root, h.cpl, h.pk, h.hit, h.words⟩

/-- Relocation changes branch destinations, not the local state effect. -/
theorem relocate (i : XInstr) (d : Int) (x : XSt) (m : Bytes) :
    act x m (withRel d i) = act x m i := by
  cases i <;> rfl

#print axioms quiet
#print axioms relocate
end FormLang.Architecture.ServicePlatformInvokeQuiet
