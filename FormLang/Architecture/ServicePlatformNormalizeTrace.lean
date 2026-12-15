import FormLang.Architecture.ServicePlatformNormalizeExact

namespace FormLang.Architecture.ServicePlatformNormalizeTrace
open Sys.X86Trap ServicePlatformNormalize BootByteWalk

/-- A successful stub determines the walked bytes, terminal state and unique fuel. -/
theorem trace {exit t pc gf u m z}
    (ok : execute exit t (deliver pc gf u) m (ServicePlatformNormalize.cost exit) = some z) :
    pc = entry exit ∧ ∃ post,
      ServicePlatformStepRead.gather t pc m (code exit).length = some (code exit, post) ∧
      run pc (code exit) (ServicePlatformNormalize.cost exit) ⟨deliver pc gf u, post⟩ = some z ∧
      z = finish exit (deliver pc gf u) post ∧ z.cpu.rip = 0x100239 ∧
      ∀ j, execute exit t (deliver pc gf u) m j = if j = ServicePlatformNormalize.cost exit then some z else none := by
  have rip : (deliver pc gf u).rip = pc := rfl
  have guards := ok
  simp only [execute, rip, guard, failure, Option.bind_eq_bind] at guards
  by_cases start : pc = entry exit
  · subst pc
    simp only [↓reduceIte, pure, Option.bind_some] at guards
    cases walk : ServicePlatformStepRead.gather t (entry exit) m (code exit).length with
    | none => simp [walk] at guards
    | some pair =>
      obtain ⟨xs, post⟩ := pair
      by_cases bytes : xs = code exit
      · subst xs
        have terminal := Option.some.inj (ok.symm.trans (complete walk))
        subst z
        exact ⟨rfl, post, rfl, path exit gf u post, rfl, rfl,
          ServicePlatformNormalize.exact exit gf u walk⟩
      · simp [walk, bytes] at guards
  · simp [start] at guards

#print axioms trace
end FormLang.Architecture.ServicePlatformNormalizeTrace
