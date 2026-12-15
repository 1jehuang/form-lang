import FormLang.Architecture.ServicePlatformNormalizeTrace
import FormLang.Architecture.ServicePlatformExitRun

namespace FormLang.Architecture.ServicePlatformNormalizeExit

/-- Successful exit delivery fixes the saved IP, gate target and exact stub fuel. -/
theorem path {i u s ip m gf e}
    (p : ServicePlatformExitRun.deliverAt i u s ip m gf = some e) :
    ip = 0x200044 ∧ ServicePlatformIntRead.select m 129 = some 0x100232 ∧
    let a := ServicePlatformExitRun.source u s ip m
    let hw := Sys.X86Trap.deliver 0x100232 gf a
    ∀ j, ServicePlatformNormalize.execute true (ServiceHandoff.jobId i) hw
      (ServicePlatformIntFrame.hardware m a) j = if j = 2 then some ⟨e.trap,e.ram⟩ else none := by
  unfold ServicePlatformExitRun.deliverAt at p
  obtain ⟨_, valid, rest⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨pc, selected, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨z, executed, result⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨target, _, _, _, _, _, fuel⟩ := ServicePlatformNormalizeTrace.trace executed
  subst pc
  cases Option.some.inj result
  unfold guard at valid
  split at valid
  · rename_i checks
    exact ⟨checks.1, selected, fuel⟩
  · cases valid

#print axioms path
end FormLang.Architecture.ServicePlatformNormalizeExit
