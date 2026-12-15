import FormLang.Architecture.ServicePlatformNormalizeExit
import FormLang.Architecture.ServicePlatformNormalizeYield
import FormLang.Architecture.ServicePlatformNormalizeFrame

namespace FormLang.Architecture.ServicePlatformNormalizeWitness
open ServicePlatformNormalize

/-- Every successful prefix shares the exact event run's post-walk memory. -/
def Witness (exit job : Bool) (gf : Nat → Nat) (u : Sys.X86Trap.St)
    (m : BootByteWalk.Bytes) (e : ServicePlatformIntRun.Event) : Prop :=
  let pc := entry exit
  let hw := Sys.X86Trap.deliver pc gf u
  let mem := ServicePlatformIntFrame.hardware m u
  let t := ServiceHandoff.jobId job
  let result : State := ⟨e.trap, e.ram⟩
  ∃ post, ServicePlatformStepRead.gather t pc mem (code exit).length = some (code exit, post) ∧
    run pc (code exit) (ServicePlatformNormalize.cost exit) ⟨hw, post⟩ = some result ∧
    (∀ j, execute exit t hw mem j = if j = ServicePlatformNormalize.cost exit then some result else none) ∧
    ∀ j z, run pc (code exit) j ⟨hw, post⟩ = some z →
      j ≤ ServicePlatformNormalize.cost exit ∧ (z.cpu.rip = 0x100239 ↔ j = ServicePlatformNormalize.cost exit) ∧
      z.cpu.gpr = u.gpr ∧ z.cpu.rflags = gf u.rflags ∧
      ∀ a, (a < 8*u.rsp0-56 ∨ 8*u.rsp0-48+8 ≤ a) → z.ram a = post a

private theorem of_exact (exit job : Bool) (gf : Nat → Nat) (u : Sys.X86Trap.St)
    (m : BootByteWalk.Bytes) (e : ServicePlatformIntRun.Event)
    (exactFuel : ∀ j, execute exit (ServiceHandoff.jobId job)
      (Sys.X86Trap.deliver (entry exit) gf u) (ServicePlatformIntFrame.hardware m u) j =
        if j = ServicePlatformNormalize.cost exit then some ⟨e.trap, e.ram⟩ else none) : Witness exit job gf u m e := by
  have ok := exactFuel (ServicePlatformNormalize.cost exit)
  simp only [↓reduceIte] at ok
  obtain ⟨_, post, walk, ran, _⟩ := ServicePlatformNormalizeTrace.trace ok
  exact ⟨post, walk, ran, exactFuel, fun _ _ cut =>
    ServicePlatformNormalizeFrame.frame exit gf u post cut⟩

theorem yield_at {job o gf e} (p : ServicePlatformIntRun.runAt job o gf = some e) :
    ∃ m, ServicePlatformUserFetch.fetch o = some (.int 128, 2, m) ∧
      ServicePlatformIntRead.select m 128 = some 0x100229 ∧
      Witness false job gf (ServicePlatformIntRun.source o.user m 2) m e := by
  obtain ⟨m, fetched, selected, fuel⟩ := ServicePlatformNormalizeYield.path p
  exact ⟨m, fetched, selected, of_exact false job gf _ m e fuel⟩

theorem exit_at {job u s ip m gf e}
    (p : ServicePlatformExitRun.deliverAt job u s ip m gf = some e) :
    ip = 0x200044 ∧ ServicePlatformIntRead.select m 129 = some 0x100232 ∧
      Witness true job gf (ServicePlatformExitRun.source u s ip m) m e := by
  obtain ⟨saved, selected, fuel⟩ := ServicePlatformNormalizeExit.path p
  exact ⟨saved, selected, of_exact true job gf _ m e fuel⟩

#print axioms yield_at
#print axioms exit_at
end FormLang.Architecture.ServicePlatformNormalizeWitness
