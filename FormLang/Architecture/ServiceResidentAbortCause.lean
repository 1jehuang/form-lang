import FormLang.Architecture.ServiceResidentTrafficPoll

namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic
open ServicePilotWirePoll (Status)

def Cause (s : Status) (tx : Bool) (i j : Nat) : Prop :=
  (j = i+1000000 ∧ Quiet s tx i 1000000) ∨
  ∃ n < 1000000, j = i+n+1 ∧ Quiet s tx i n ∧ s (i+n) &&& 0x1e ≠ 0

private theorem window (s : Status) (tx : Bool) (i fuel : Nat) :
    Quiet s tx i fuel ∨ ∃ n < fuel, Quiet s tx i n ∧
      (s (i+n) &&& 0x1e ≠ 0 ∨ Ready s tx (i+n)) := by
  induction fuel with
  | zero => exact .inl fun _ h => absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    rcases ih with q | ⟨n, lt, stop⟩
    · by_cases clean : s (i+m) &&& 0x1e = 0
      · by_cases miss : s (i+m) &&& (if tx then 0x20 else 1) = 0
        · left
          intro k lt
          rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h | rfl
          · exact q k h
          · exact ⟨clean, miss⟩
        · exact .inr ⟨m, Nat.lt_succ_self _, q, .inr ⟨clean, miss⟩⟩
      · exact .inr ⟨m, Nat.lt_succ_self _, q, .inl clean⟩
    · exact .inr ⟨n, Nat.lt_succ_of_lt lt, stop⟩

variable {s : Status} {i j : Nat} {op : Traffic.Op} {pass : Bool}

private theorem classify (fixed : op.waits = false) (a : Poll s i op j pass) :
    (i < j ∧ j ≤ i+1000000) ∧ (pass = false → Cause s op.transmit i j) := by
  rcases window s op.transmit i 1000000 with q | ⟨n, lt, q, bad | hit⟩
  · obtain ⟨rfl, _⟩ := a.unique (timeout fixed q)
    exact ⟨by omega, fun _ => .inl ⟨rfl, q⟩⟩
  · obtain ⟨rfl, _⟩ := a.unique (errored q bad fun _ => lt)
    exact ⟨by omega, fun _ => .inr ⟨n, lt, rfl, q, bad⟩⟩
  · obtain ⟨rfl, rfl⟩ := a.unique (ready q hit fun _ => lt)
    exact ⟨by omega, by intro h; contradiction⟩

theorem cause (fixed : op.waits = false) : Poll s i op j false ↔ Cause s op.transmit i j := by
  refine ⟨fun a => (classify fixed a).2 rfl, ?_⟩
  rintro (⟨rfl, q⟩ | ⟨n, lt, rfl, q, bad⟩)
  · exact timeout fixed q
  · exact errored q bad fun _ => lt

theorem bounds (fixed : op.waits = false) (a : Poll s i op j pass) :
    i < j ∧ j ≤ i+1000000 := (classify fixed a).1

#print axioms cause
#print axioms bounds

end FormLang.Architecture.ServiceResident.Abort
