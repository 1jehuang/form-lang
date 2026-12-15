import FormLang.Architecture.ServicePlatformNormalizeTrace
import FormLang.Architecture.ServicePlatformIntRun

namespace FormLang.Architecture.ServicePlatformNormalizeYield
open ServicePlatformIntRun

/-- Successful user yield determines the gate target and the unique stub fuel. -/
theorem path {i o gf e} (p : ServicePlatformIntRun.runAt i o gf = some e) :
    ∃ m, ServicePlatformUserFetch.fetch o = some (.int 128, 2, m) ∧
      ServicePlatformIntRead.select m 128 = some 0x100229 ∧
      let u := ServicePlatformIntRun.source o.user m 2
      let hw := Sys.X86Trap.deliver 0x100229 gf u
      ∀ j, ServicePlatformNormalize.execute false (ServiceHandoff.jobId i) hw
        (ServicePlatformIntFrame.hardware m u) j =
        if j = 3 then some ⟨e.trap, e.ram⟩ else none := by
  simp only [runAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at p
  obtain ⟨result, fetched, ok⟩ := p
  split at ok
  rotate_left
  · cases ok
  rename_i v len m
  simp only [deliverAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at ok
  obtain ⟨_, gate, pc, selected, _, _, z, executed, rfl⟩ := ok
  unfold guard at gate
  split at gate
  rotate_left
  · cases gate
  next valid =>
    obtain ⟨rfl, rfl, _⟩ := valid
    obtain ⟨rfl, _, _, _, _, _, unique⟩ := ServicePlatformNormalizeTrace.trace executed
    exact ⟨m, fetched, selected, unique⟩

#print axioms path
end FormLang.Architecture.ServicePlatformNormalizeYield
