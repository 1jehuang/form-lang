import FormLang.Architecture.ServiceResidentHelloChain
import FormLang.Architecture.ServiceResidentHelloCausal
import FormLang.Architecture.ServiceResidentHelloCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open Backend.X64
open ServicePilotWirePoll (Status)

/-- Status samples consumed by the projected greeting, retained during scrub. -/
def count : State → Nat
  | .setup _ => 0
  | .serial _ u | .scrub _ u _ => u.reads

variable {x : XSt} {ie : Bool} {st : Status} {n : Nat} {s t : State}

private theorem one {m : Prime.Mem} {u : S} : run m st 1 u = step m st u := by
  rw [run]
  cases step m st u <;> rfl

private theorem stableStep (h : stepAt x ie st s = some t) (alt : Status) :
    count s ≤ count t ∧
    ((∀ i, i < count t → alt i = st i) → stepAt x ie alt s = some t) := by
  cases s with
  | setup p => exact ⟨Nat.zero_le _, fun _ => h⟩
  | scrub p u v =>
    refine ⟨?_, fun _ => h⟩
    rw [stepAt, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    exact Nat.le_refl _
  | serial p u =>
    rw [stepAt, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    rw [← one] at hv
    have handCount : count (hand x ie p v) = v.reads := by
      unfold hand
      split <;> rfl
    rw [handCount]
    obtain ⟨_, _, _, a, b, _⟩ := «prefix» hv 0 (Nat.zero_le _)
    refine ⟨Nat.le_trans a b, fun same => ?_⟩
    rw [stepAt, ← one, causal hv alt (fun i _ => same i)]
    rfl

private theorem stableRun (h : runAt x ie st n s = some t) (alt : Status) :
    count s ≤ count t ∧
    ((∀ i, i < count t → alt i = st i) → runAt x ie alt n s = some t) := by
  induction n generalizing s with
  | zero =>
    rw [runAt] at h
    cases h
    exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | succ n ih =>
    rw [runAt] at h
    cases e : stepAt x ie st s with
    | none => rw [e] at h; contradiction
    | some u =>
      rw [e] at h
      obtain ⟨su, first⟩ := stableStep e alt
      obtain ⟨ut, rest⟩ := ih (s := u) h
      refine ⟨Nat.le_trans su ut, fun same => ?_⟩
      rw [runAt, first (fun i lt => same i (Nat.lt_of_lt_of_le lt ut))]
      exact rest same

theorem future (h : runAt x ie st n s = some t) (alt : ServicePilotWirePoll.Status)
    (same : ∀ i, i < count t → alt i = st i) : runAt x ie alt n s = some t :=
  (stableRun h alt).2 same

theorem ordered (h : runAt x ie st n s = some t) : count s ≤ count t :=
  (stableRun h st).1

#print axioms future
#print axioms ordered
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
