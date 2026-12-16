import FormLang.Architecture.ServiceResidentEnrollOutcome

/-! Startup boundary in the fixed 64-bit resident projection only. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

theorem startup {h : Header} (v : h.Valid) : opening h = Traffic.startup h := by
  simp only [opening, Traffic.startup, Header.bytes, payload, ite_eq_right v.enabled,
    Hello.bytes, Traffic.receive, List.map_append, List.append_assoc]

private theorem suffix {st : Status} {i k j : Nat} {front rest : List Traffic.Op}
    (pre : Traffic.Walk st i front k true front)
    (full : Traffic.Walk st i (front ++ rest) j true (front ++ rest)) :
    Traffic.Walk st k rest j true rest := by
  induction front generalizing i with
  | nil => cases pre; exact full
  | cons op front ih =>
    cases pre with
    | move p next =>
      cases full with
      | move q tail =>
        obtain ⟨rfl, _⟩ := p.unique q
        exact ih next tail

theorem opening_walk {ram x st d h v bs j} (a : Started ram x st d h v)
    (w : Traffic.Walk st 0 (Traffic.schedule h bs) j true (Traffic.schedule h bs))
    (pre : Traffic.Walk st 0 (opening h) v.reads true (opening h)) :
    Traffic.Walk st v.reads (Traffic.rounds h h.start bs) j true (Traffic.rounds h h.start bs) := by
  rw [startup a.valid] at pre
  exact suffix pre w

#print axioms startup
#print axioms opening_walk

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
