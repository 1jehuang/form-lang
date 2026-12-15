import FormLang.Architecture.ServicePlatformHandlerReads
import FormLang.Architecture.ServicePlatformSettleDispatchRun

namespace FormLang.Architecture.ServicePlatformPaidReads
open ServicePlatformSettleDispatchRun
open BootSerialReturn (S)

private theorem miss {lsr m s} (p : ServicePlatformHandlerStep.step lsr m s = none)
    (other : Nat → Nat) : ServicePlatformHandlerStep.step other m s = none := by
  simp only [ServicePlatformHandlerStep.step, ServicePlatformHandlerStep.decode] at *
  repeat' split at p <;> rename_i h <;> simp only [h, ite_false, ite_true]
  all_goals first | exact p | simpa only [Option.map_eq_none_iff] using p

private theorem fallback {a : Option S} {b : Unit → Option S} {t : S}
    (p : a.orElse b = some t) : a = some t ∨ b () = some t := by
  cases a with
  | none => exact .inr p
  | some _ => exact .inl p

private theorem single {lsr m s t} (p : step lsr m s = some t) :
    (s.reads ≤ t.reads ∧ t.reads ≤ s.reads + 1) ∧
    ∀ other : Nat → Nat, (∀ j, s.reads ≤ j → j < t.reads → other j = lsr j) →
      step other m s = some t := by
  simp only [step, ServicePlatformSettleRun.step] at *
  cases h : ServicePlatformHandlerStep.step lsr m s with
  | some u =>
    rw [h] at p
    cases Option.some.inj p
    have one : ServicePlatformHandlerStep.run lsr m 1 s = some t := by
      rw [ServicePlatformHandlerStep.run, ServicePlatformHandlerRun.run, h]; rfl
    refine ⟨ServicePlatformHandlerReads.bounds one, fun other same => ?_⟩
    have q := ServicePlatformHandlerReads.transfer one same
    obtain ⟨v,hv,e⟩ := Option.bind_eq_some_iff.mp q
    cases Option.some.inj e
    rw [hv]; rfl
  | none =>
    rw [h] at p
    refine ⟨?_, fun other _ => ?_⟩
    · suffices t.reads = s.reads by omega
      rcases fallback p with q | q
      · simp only [Option.orElse] at q
        split at q
        · obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp q
          rfl
        obtain ⟨⟨op,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp q
        cases op <;> try rfl
        simp only [ServicePlatformSettleStep.act]
        split <;> rfl
      · split at q
        · obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp q
          rfl
        obtain ⟨⟨op,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp q
        cases op <;> rfl
    · rw [miss h other]
      exact p

theorem bounds {lsr m n s t} (p : run lsr m n s = some t) :
    s.reads ≤ t.reads ∧ t.reads ≤ s.reads + n := by
  induction n generalizing s with
  | zero =>
    cases Option.some.inj p
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨u,h,q⟩ := Option.bind_eq_some_iff.mp p
    have := (single h).1
    have := ih q
    omega

theorem transfer {lsr m n s t} (p : run lsr m n s = some t) {other : Nat → Nat}
    (same : ∀ j, s.reads ≤ j → j < t.reads → other j = lsr j) :
    run other m n s = some t := by
  induction n generalizing s with
  | zero => exact p
  | succ n ih =>
    obtain ⟨u,h,q⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨advance,replay⟩ := single h
    have := (bounds q).1
    exact Option.bind_eq_some_iff.mpr ⟨u, replay other (fun j lo _ => same j lo (by omega)),
      ih q (fun j _ => same j (by omega))⟩

#print axioms bounds
#print axioms transfer
end FormLang.Architecture.ServicePlatformPaidReads
