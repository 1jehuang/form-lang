import FormLang.Architecture.ServicePlatformExitTail

namespace FormLang.Architecture.ServicePlatformSerialRow
open Backend.X64 Backend.X64ShippedAccept BootSerialReturn
open ServicePlatformExitTail (runAt rowAt)
open ServicePlatformExitFuel (attempt exact_run unique)
open ServicePlatformExitReport (sourceAt)

private theorem bounds {c lsr s t n} (p : BootSerialReturn.Run lsr c s t n) :
    s.reads ≤ t.reads ∧ t.reads ≤ s.reads + n := by
  induction p with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @step s t op len n _ _ ih =>
    have step : (BootSerialReturn.exec lsr op len s).reads = s.reads ∨
        (BootSerialReturn.exec lsr op len s).reads = s.reads + 1 := by
      cases op <;> first | exact Or.inl rfl | exact Or.inr rfl
    omega

/-- Only IN consults the oracle, and it advances the cursor past that index. -/
theorem transfer {c lsr s t n} (p : BootSerialReturn.Run lsr c s t n) {other : Nat → Nat}
    (agree : ∀ k, k < t.reads → other k = lsr k) : BootSerialReturn.Run other c s t n := by
  induction p with
  | refl => exact .refl _
  | @step s t op len n dec rest ih =>
    refine .step dec ?_
    have same : BootSerialReturn.exec other op len s = BootSerialReturn.exec lsr op len s := by
      cases op <;> try rfl
      simp only [BootSerialReturn.exec, agree s.reads (bounds rest).1]
    rw [same]
    exact ih agree

attribute [local irreducible] Receipt.route in
private theorem expose {i lsr x a n t z} (ok : runAt i lsr x a n = some (t,z)) :
    (∀ oracle j, rowAt i oracle x a j = attempt oracle a.ram j
      (sourceAt i (ServicePlatformExitWarm.irqAt i (a.kernel x)))) ∧
    attempt lsr a.ram n (sourceAt i (ServicePlatformExitWarm.irqAt i (a.kernel x))) = some t ∧
    ServicePlatformExitReplay.runAt i t = some z := by
  simp only [runAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨u,h,v,r,rfl,rfl⟩ := ok
  unfold rowAt at h ⊢
  generalize ServicePlatformExitWarm.irqAt i (a.kernel x) = y at h ⊢
  let check := fun (oracle : Nat → Nat) (j : Nat) => do
    let .valid := Receipt.route (BootTraceSample.sample y BootSerialAccess.outer.ra) Receipt.branches
      | none
    attempt oracle a.ram j (sourceAt i y)
  change check lsr n = some u at h
  change (∀ oracle j, check oracle j = _) ∧ _
  unfold check at h ⊢
  split at h
  · exact ⟨fun _ _ => rfl, h, r⟩
  · cases h

theorem reads {i lsr x a n t z} (ok : runAt i lsr x a n = some (t,z)) : t.reads ≤ n := by
  have h := (bounds (exact_run.mp (expose ok).2.1).1).2
  change t.reads ≤ 0 + n at h
  simpa only [Nat.zero_add] using h

theorem exact {i lsr x a n t z} (ok : runAt i lsr x a n = some (t,z))
    {other : Nat → Nat} (agree : ∀ k, k < t.reads → other k = lsr k) (j : Nat) :
    runAt i other x a j = if j = n then some (t,z) else none := by
  obtain ⟨row,actual,replay⟩ := expose ok
  obtain ⟨p,pc⟩ := exact_run.mp actual
  have hit := exact_run.mpr ⟨transfer p agree,pc⟩
  rw [runAt,row]
  split
  · next eq => simp only [eq,hit,Option.bind_eq_bind,Option.bind_some,replay,pure]
  · next ne =>
    cases h : attempt other a.ram j (sourceAt i (ServicePlatformExitWarm.irqAt i (a.kernel x))) with
    | none => rfl
    | some => exact False.elim (ne (unique h hit).2)

#print axioms transfer
#print axioms reads
#print axioms exact
end FormLang.Architecture.ServicePlatformSerialRow
