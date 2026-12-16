import FormLang.Architecture.ServiceResidentRawUnique

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident ServiceResidentWitnessElf

private theorem roundsPrefix {h : Header} {s : State} {bs : List Batch}
    (offers : Offers h s.count bs) (limit : Nat) :
    ∃ ops tag tail, Raw.Script h s limit ops tag ∧ Traffic.rounds h s bs = ops ++ tail := by
  induction bs generalizing s limit with
  | nil =>
    cases limit with
    | zero => exact ⟨[], _, _, .horizon, rfl⟩
    | succ n => exact ⟨_, _, [], .last .stop, by rw [List.append_nil, Traffic.rounds]; rfl⟩
  | cons b bs ih =>
    cases limit with
    | zero => exact ⟨[], _, _, .horizon, rfl⟩
    | succ n =>
      obtain ⟨valid, rest⟩ := (Offers.cons (s := s)).mp offers
      obtain ⟨ops, tag, tail, script, eq⟩ := ih rest n
      exact ⟨_, tag, tail, .next valid script, by rw [Traffic.rounds, eq, List.append_assoc]⟩

/-- A planned resident prefix, including the stop when the horizon exceeds the offers. -/
theorem horizon {h bs} (ok : Header.Valid h) (offers : Offers h 0 bs) (limit : Nat) :
    ∃ ops tag tail, Raw.Start limit ops tag ∧ Traffic.schedule h bs = ops ++ tail := by
  obtain ⟨ops, tag, tail, script, eq⟩ := roundsPrefix (s := h.start) offers limit
  exact ⟨_, tag, tail, .good ok script, by rw [Traffic.schedule, eq, List.append_assoc]⟩

#print axioms horizon
end FormLang.Architecture.ServiceResident.Grant
