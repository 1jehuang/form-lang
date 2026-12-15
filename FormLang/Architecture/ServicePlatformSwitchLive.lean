import FormLang.Architecture.ServicePlatformPeerResume

namespace FormLang.Architecture.ServicePlatformSwitchLive
open Backend.X64 ServicePlatformFirstSwitch

theorem noWrap {x : XSt} (i : Bool) (job : x.r 0 = BootPair.token i) :
    176 ≤ x.r 0 + 16384 ∧ x.r 0 + 16384 < 2^64 := by
  rw [job]
  cases i <;> decide

/-- Invalidation describes the modeled MOV CR3, not hardware behavior. -/
theorem live {x : XSt} (i : Bool) (job : x.r 0 = BootPair.token i) :
    let root := Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096
    let y := lower (stack (switch x root) 16384) 176
    y.m.cr3 = root ∧ y.m.tlb = X86.invPcid x.m.tlb 0 ∧ y.m.psc = X86.pscInv x.m.psc 0 ∧
    y.r RSP = BootInterrupt.frame i ∧ y.cf = false ∧ y.zf = false ∧ y.df = x.df ∧
    ∀ j, j ≠ 1 → j ≠ RSP → y.r j = x.r j := by
  have h : x.m.reg 0 = BootPair.token i := job
  have frame : BootInterrupt.frame i = BootPair.token i + 16384 - 176 := by
    cases i <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  case refine_7 =>
    intro j h1 hsp
    simp only [lower, stack, switch, XSt.r, XSt.set, X86.step, X86.upd,
      ite_eq_right hsp, ite_eq_right h1]
  all_goals simp [lower, stack, switch, XSt.r, XSt.set, X86.step, X86.upd, RSP, h, frame]
  all_goals try exact fun h => False.elim ((by cases i <;> decide : ¬ Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096 / 2^63 % 2 = 1) h)
  all_goals cases i <;> decide

end FormLang.Architecture.ServicePlatformSwitchLive
