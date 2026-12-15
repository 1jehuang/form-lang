import FormLang.Architecture.ServicePlatformNormalize

namespace FormLang.Architecture.ServicePlatformNormalize
open BootByteWalk Sys.X86Trap

private theorem cut {pc : Nat} {xs : List UInt8} {s z : State} {n : Nat}
    (h : run pc xs n s = some z) (k : Nat) :
    run pc xs (n+k) s = run pc xs k z := by
  induction n generalizing s with
  | zero => simp [run] at h; subst s; rw [Nat.zero_add]
  | succ n ih =>
    rw [Nat.succ_add, run]
    rw [run] at h
    cases e : step pc xs s <;> simp [e] at h ⊢
    exact ih h

private theorem stopped (exit : Bool) (s : State) (pc : s.cpu.rip = 0x100239) (k : Nat) :
    run (entry exit) (code exit) (k+1) s = none := by
  have halt : step (entry exit) (code exit) s = none := by
    unfold step
    rw [pc]
    cases exit <;> rfl
  rw [run, halt]; rfl

/-- The common handler PC cannot be crossed, even by a longer successful run. -/
theorem exact (exit : Bool) (gf : Nat → Nat) (u : St) {t : Sys.KBootPages.Tenant}
    {m post : Bytes}
    (walk : ServicePlatformStepRead.gather t (entry exit) m (code exit).length =
      some (code exit, post)) (j : Nat) :
    let hw := deliver (entry exit) gf u
    execute exit t hw m j = if j = cost exit then some (finish exit hw post) else none := by
  let hw := deliver (entry exit) gf u
  by_cases eq : j = cost exit
  · subst j
    simp only [↓reduceIte]
    exact complete walk
  have pc : hw.rip = entry exit := rfl
  change execute exit t hw m j = _
  simp only [eq, execute, pc, walk, guard, ↓reduceIte, Option.bind_eq_bind,
    pure, Option.bind_some]
  have full : run (entry exit) (code exit) (cost exit) ⟨hw,post⟩ = some (finish exit hw post) :=
    path exit gf u post
  cases part : run (entry exit) (code exit) j ⟨hw,post⟩ with
  | none => rfl
  | some s =>
    by_cases target : s.cpu.rip = 0x100239
    · by_cases short : j < cost exit
      · have h := (cut part (cost exit - j - 1 + 1)).trans (stopped exit s target _)
        rw [show j + (cost exit - j - 1 + 1) = cost exit by omega, full] at h
        contradiction
      · have h := (cut full (j - cost exit - 1 + 1)).trans (stopped exit _ rfl _)
        rw [show cost exit + (j - cost exit - 1 + 1) = j by omega, part] at h
        contradiction
    · simp [target]

#print axioms exact
end FormLang.Architecture.ServicePlatformNormalize
