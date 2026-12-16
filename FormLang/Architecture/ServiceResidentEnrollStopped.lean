import FormLang.Architecture.ServiceResidentReview

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResident

/-- A stopped receipt covers the entire offered schedule in the fixed 64-bit
resident projection. This makes no hardware or C reachability claim. -/
theorem whole {ram x f st d limit j ops h bs} {t : Stream.Trace} {m n u}
    (wire : Session t.input t.output h bs t.entries u)
    (r : Raw.Receipt ram x f st d limit j ops .stopped)
    (obs : Grant.Observed ram x f st j ops .stopped h bs t m n) :
    ops = Traffic.schedule h bs ∧
    Traffic.Walk st 0 (Traffic.schedule h bs) j true (Traffic.schedule h bs) := by
  obtain ⟨tail, order⟩ := obs.order
  obtain ⟨rx, tx, _⟩ := obs.done rfl
  have len : ops.length = (Traffic.schedule h bs).length := by
    rw [Traffic.length ops, rx, tx, (Traffic.ordered wire).data]
  have eq : ops = Traffic.schedule h bs := by
    rw [order, List.length_append] at len
    have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
    rw [order, empty, List.append_nil]
  refine ⟨eq, ?_⟩
  rw [← eq]
  cases r.result with
  | stopped _ done =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, completion⟩ := done.endState
    exact completion.transferred

#print axioms whole
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
