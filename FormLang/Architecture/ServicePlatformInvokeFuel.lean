import FormLang.Architecture.ServicePlatformInvokeStep

namespace FormLang.Architecture.ServicePlatformInvokeFuel
open Backend.X64 BootByteWalk ServicePlatformInvokeStep

def attempt (k pc : Nat) (x : XSt) (m : Bytes) : Option Result := do
  let (p,y,b) ← run k pc x m
  leave p y b

private theorem terminal {pc x m r} (h : leave pc x m = some r) : step pc x m = none := by
  cases hf : fetch pc x m with
  | none => simp [step, hf]
  | some w =>
    obtain ⟨i,n,b⟩ := w
    simp only [leave, hf, Option.bind_eq_bind, Option.bind_some] at h
    split at h <;> try contradiction
    rename_i heq
    cases heq
    simp [step, hf, act, Option.bind_eq_bind]

/-- A successful return fixes the last reachable body prefix. -/
theorem window {n pc x m r} (h : attempt n pc x m = some r) (k : Nat) :
    (run k pc x m).isSome ↔ k ≤ n := by
  induction n generalizing pc x m k with
  | zero =>
    have stop := terminal (pc := pc) (x := x) (m := m) (r := r) h
    cases k <;> simp [run, stop]
  | succ n ih =>
    cases hs : step pc x m with
    | none => simp [attempt, run, hs] at h
    | some w =>
      obtain ⟨q,y,b⟩ := w
      simp only [attempt, run, hs, Option.bind_eq_bind, Option.bind_some] at h
      cases k with
      | zero => simp [run]
      | succ k =>
        simpa only [run, hs, Option.bind_eq_bind, Option.bind_some, Nat.succ_le_succ_iff] using
          ih (pc := q) (x := y) (m := b) h k

theorem exact_length {n k pc x m r} (h : attempt n pc x m = some r) :
    (attempt k pc x m).isSome ↔ k = n := by
  constructor
  · intro hk
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp hk
    exact Nat.le_antisymm ((window h k).mp ((window hs k).mpr (Nat.le_refl _)))
      ((window hs n).mp ((window h n).mpr (Nat.le_refl _)))
  · rintro rfl
    simp [h]

#print axioms window
#print axioms exact_length
end FormLang.Architecture.ServicePlatformInvokeFuel
