import FormLang.Architecture.ServiceResidentEnrollChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {x : XSt} {ie : Bool} {st d : Status} {n : Nat} {s t : State}

private theorem headerStable {u v : S} (h : step st d u = some v) :
    u.reads ≤ v.reads ∧ u.rx ≤ v.rx ∧ ∀ alt data : Status,
      (∀ q, q < v.reads → alt q = st q) → (∀ q, q < v.rx → data q = d q) →
      step alt data u = some v := by
  have one (a b : Status) : run a b 1 u = step a b u := by
    rw [run]
    cases step a b u <;> rfl
  rw [← one] at h
  obtain ⟨l,r,_,rep⟩ := run_effect h
  refine ⟨l,r,fun a b A B => ?_⟩
  rw [← one]
  exact rep a b (fun q _ => A q) (fun q _ => B q)

private theorem stableStep (h : stepAt x ie st d s = some t) :
    reads s ≤ reads t ∧ cursor s ≤ cursor t ∧ ∀ alt data : Status,
      (∀ q, q < reads t → alt q = st q) → (∀ q, q < cursor t → data q = d q) →
      stepAt x ie alt data s = some t := by
  cases s with
  | prior u =>
    rw [stepAt, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    have one (a b : Status) : Nonce.runAt x ie a b 1 u = Nonce.stepAt x ie a b u := by
      rw [Nonce.runAt]
      cases Nonce.stepAt x ie a b u <;> rfl
    rw [← one] at hv
    obtain ⟨l,r,replay⟩ := Nonce.stable hv
    have counts : reads (enter v) = Nonce.reads v ∧ cursor (enter v) = Nonce.cursor v := by
      cases v with
      | intake => rw [enter]; split <;> exact ⟨rfl,rfl⟩
      | _ => exact ⟨rfl,rfl⟩
    rw [counts.1, counts.2]
    refine ⟨l,r,fun alt data A B => ?_⟩
    rw [stepAt, ← one, replay alt data A B]
    rfl
  | header u =>
    rw [stepAt, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨a,b,replay⟩ := headerStable hv
    have counts : reads (hand ie v) = v.reads ∧ cursor (hand ie v) = v.rx := by
      unfold hand
      split <;> exact ⟨rfl, rfl⟩
    rw [counts.1, counts.2]
    refine ⟨a,b,fun alt data A B => ?_⟩
    rw [stepAt, replay alt data A B]
    rfl
  | refusal v w =>
    rw [stepAt, Option.map_eq_some_iff] at h
    obtain ⟨w', hw, rfl⟩ := h
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ => ?_⟩
    rw [stepAt, hw]
    rfl

/-- Every successful projected prefix depends only on the two consumed tape prefixes. -/
theorem stable (h : runAt x ie st d n s = some t) :
    reads s ≤ reads t ∧ cursor s ≤ cursor t ∧ ∀ alt data : Status,
      (∀ q, q < reads t → alt q = st q) → (∀ q, q < cursor t → data q = d q) →
      runAt x ie alt data n s = some t := by
  induction n generalizing s with
  | zero =>
    rw [runAt] at h
    cases h
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    rw [runAt] at h
    cases e : stepAt x ie st d s with
    | none => rw [e] at h; contradiction
    | some u =>
      rw [e] at h
      obtain ⟨a,b,first⟩ := stableStep e
      obtain ⟨c,f,rest⟩ := ih (s := u) h
      refine ⟨Nat.le_trans a c, Nat.le_trans b f, fun alt data A B => ?_⟩
      rw [runAt, first alt data (fun q l => A q (Nat.lt_of_lt_of_le l c))
        (fun q l => B q (Nat.lt_of_lt_of_le l f))]
      exact rest alt data A B

#print axioms stable
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
