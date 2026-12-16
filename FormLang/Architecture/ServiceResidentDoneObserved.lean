import FormLang.Architecture.ServiceResidentDoneOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

private theorem recover {ram x h s st d f n t} (a : Entry ram x h s)
    (p : drive st d f n s = some t) :
    Flow st d f n s t ∧ (endPC t.pc → Decision ram x h st d f s n t) := by
  have defined : drive st d f n s ≠ none := by rw [p]; exact nofun
  have quiet (cut : ∃ v, Flow st d f n s v ∧ v.rx = s.rx ∧ ¬ endPC v.pc) :
      Flow st d f n s t ∧ (endPC t.pc → Decision ram x h st d f s n t) := by
    obtain ⟨v, path, _, off⟩ := cut
    have eq := Option.some.inj (path.run.symm.trans p)
    subst v
    exact ⟨path, fun exit => (off exit).elim⟩
  rcases a.total st d f with inf | ⟨k, u, stuck⟩ | ⟨k, u, decision⟩
  · exact quiet (quiet_forever inf n)
  · obtain ⟨cost, cuts⟩ := parked stuck
    exact quiet (cuts n ((cost n).mp defined))
  · have c := decision.clock
    obtain ⟨v, run, path, _⟩ := c.cuts n ((c.cost n).mp defined)
    have eq := Option.some.inj (run.symm.trans p)
    subst v
    refine ⟨path, fun exit => ?_⟩
    have fuel := (c.first n).mp ⟨t, p, exit⟩
    subst k
    have state := Option.some.inj (c.path.run.symm.trans p)
    subst u
    exact decision

theorem Entry.path {ram x h s st d f n t} (a : Entry ram x h s)
    (p : drive st d f n s = some t) : Flow st d f n s t :=
  (recover a p).1

theorem Entry.observed {ram x h s st d f n t} (a : Entry ram x h s)
    (p : drive st d f n s = some t) (exit : endPC t.pc) : Decision ram x h st d f s n t :=
  (recover a p).2 exit

#print axioms Entry.path
#print axioms Entry.observed

end FormLang.Architecture.ServiceResidentWitnessElf.Done
