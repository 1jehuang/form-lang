import FormLang.Architecture.ServicePlatformHandlerStep

namespace FormLang.Architecture.ServicePlatformHandlerReads
open ServicePlatformHandlerStep
open BootSerialReturn (S)

private theorem unchanged {α : Type} {fetch : Nat → Option (α × Nat)}
    {act : α → Nat → S → S} {s t : S} (p : decode fetch act s = some t)
    (keep : ∀ op len, (act op len s).reads = s.reads) : t.reads = s.reads := by
  obtain ⟨⟨op,len⟩,_,rfl⟩ := Option.map_eq_some_iff.mp p
  exact keep op len

private theorem single {lsr m s t} (p : step lsr m s = some t) :
    (t.reads = s.reads ∨ t.reads = s.reads + 1) ∧
    ∀ other : Nat → Nat, (s.reads < t.reads → other s.reads = lsr s.reads) →
      step other m s = some t := by
  unfold step at *
  dsimp only at *
  split at p <;> rename_i h <;> simp only [h, ite_false]
  · exact ⟨.inl (unchanged p (by intro op len; cases op <;> rfl)), fun _ _ => p⟩
  split at p <;> rename_i h <;> simp only [h, ite_false]
  · exact ⟨.inl (unchanged p (by intro op len; cases op <;> rfl)), fun _ _ => p⟩
  split at p <;> rename_i h <;> simp only [h, ite_true, ite_false]
  · exact ⟨.inl (unchanged p (by intro op len; cases op <;> rfl)), fun _ _ => p⟩
  split at p <;> rename_i h <;> simp only [h, ite_false]
  · refine ⟨.inl ?_, fun _ _ => p⟩
    obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp p
    rfl
  obtain ⟨⟨op,len⟩,f,rfl⟩ := Option.map_eq_some_iff.mp p
  constructor
  · cases op <;> first | exact Or.inl rfl | exact Or.inr rfl
  intro other agree
  refine Option.map_eq_some_iff.mpr ⟨(op,len),f,?_⟩
  cases op <;> try rfl
  simp only [BootSerialReturn.exec, agree (Nat.lt_succ_self _)]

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
    exact Option.bind_eq_some_iff.mpr ⟨u, replay other (fun _ => same _ (Nat.le_refl _) (by omega)),
      ih q (fun j _ => same j (by omega))⟩

#print axioms bounds
#print axioms transfer
end FormLang.Architecture.ServicePlatformHandlerReads
