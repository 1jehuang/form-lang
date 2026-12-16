import FormLang.Architecture.ServiceResidentNonceChain
import FormLang.Architecture.ServiceResidentNonceCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64
open ServicePilotWirePoll (Status)

variable {x : XSt} {ie : Bool} {st d : Status} {n : Nat} {s t : State}

private theorem helloOne {u : Hello.State} : Hello.runAt x ie st 1 u = Hello.stepAt x ie st u := by
  rw [Hello.runAt]
  cases Hello.stepAt x ie st u <;> rfl

private theorem intakeStable {u v : S} (h : step st d u = some v) :
    u.reads ≤ v.reads ∧ u.rx ≤ v.rx ∧ ∀ alt data : Status,
      (∀ q, q < v.reads → alt q = st q) → (∀ q, q < v.rx → data q = d q) →
      step alt data u = some v := by
  unfold step at *
  split at h
  · contradiction
  rename_i go
  simp only [ite_eq_right go]
  cases hf : fetch u.base.m.mem u.pc with
  | none => rw [hf] at h; contradiction
  | some pair =>
    obtain ⟨op,k⟩ := pair
    rw [hf] at h
    change (if port u op then some (act st d op k u) else none) = some v at h
    change _ ∧ _ ∧ ∀ alt data : Status, _ → _ → (if port u op then some (act alt data op k u) else none) = some v
    split at h
    · rename_i ok
      simp only [ok, ite_true]
      cases h
      cases op
      case input =>
        simp only [act]
        split
        · refine ⟨Nat.le_succ _, Nat.le_refl _, fun alt data a _ => ?_⟩
          rw [a _ (Nat.lt_succ_self _)]
        · refine ⟨Nat.le_refl _, Nat.le_succ _, fun alt data _ b => ?_⟩
          rw [b _ (Nat.lt_succ_self _)]
      all_goals exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ => rfl⟩
    · contradiction

private theorem stableStep (h : stepAt x ie st d s = some t) :
    reads s ≤ reads t ∧ cursor s ≤ cursor t ∧ ∀ alt data : Status,
      (∀ q, q < reads t → alt q = st q) → (∀ q, q < cursor t → data q = d q) →
      stepAt x ie alt data s = some t := by
  cases s with
  | prior u =>
    rw [stepAt, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    rw [← helloOne] at hv
    have count : reads (enter x v) = Hello.count v := by
      cases v with
      | serial => rw [enter]; split <;> rfl
      | _ => rfl
    rw [count]
    refine ⟨Hello.ordered hv, Nat.zero_le _, fun alt _ a _ => ?_⟩
    rw [stepAt, ← helloOne, Hello.future hv alt a]
    rfl
  | intake p u =>
    rw [stepAt, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨a,b,replay⟩ := intakeStable hv
    have counts : reads (hand x ie p v) = v.reads ∧ cursor (hand x ie p v) = v.rx := by
      unfold hand
      split <;> exact ⟨rfl, rfl⟩
    rw [counts.1, counts.2]
    refine ⟨a,b,fun alt data A B => ?_⟩
    rw [stepAt, replay alt data A B]
    rfl
  | refusal p v w =>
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
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
