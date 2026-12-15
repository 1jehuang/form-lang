import FormLang.Architecture.ServicePlatformVoluntaryFrame
import FormLang.Architecture.ServicePlatformVoluntaryInput
import FormLang.Architecture.ServicePlatformVoluntaryTrace

namespace FormLang.Architecture.ServicePlatformVoluntaryOperands
open Backend.X64 BootInterrupt ServicePlatformVoluntaryInput ServicePlatformVoluntaryTrace

theorem fields {o e i} (s : ServicePlatformYieldState.State o e i) :
    let x := exec1 .ret (ready (cpu i o e))
    x.m.mem (x.r RSP + 120) = 128 ∧ x.m.mem (x.r RSP + 168) = 0x1b ∧
    x.m.mem (x.r RSP + 160) = 0x205000 ∧ x.m.mem (x.r RSP + 136) = 0x200002 ∧
    x.r 3 = BootPair.token i ∧ x.m.mem (x.r 3 + 16) = BootPair.token (!i) := by
  have h := incoming s
  obtain ⟨_, sp, mem, _, reg⟩ := ret h
  have job : (ready (cpu i o e)).r 3 = BootPair.token i :=
    (ServicePlatformVoluntaryFrame.regs h).2.2.1
  have same := (ServicePlatformVoluntaryFrame.saved h).2.2
  dsimp only
  rw [sp, mem, reg 3 (by decide), job]
  refine ⟨(same _ (.inr (Nat.le_refl _))).trans s.input.vec, ?_, ?_, ?_, rfl, ?_⟩
  · exact (same (frame i + 168) (.inr (by omega))).trans s.input.ss
  · exact (same (frame i + 160) (.inr (by omega))).trans s.input.rsp
  · exact (same (frame i + 136) (.inr (by omega))).trans s.input.ip
  · exact (same (BootPair.token i + 16) (by cases i <;> decide)).trans s.other

#print axioms fields
end FormLang.Architecture.ServicePlatformVoluntaryOperands
