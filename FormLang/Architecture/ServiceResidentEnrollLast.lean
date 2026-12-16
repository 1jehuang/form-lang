import FormLang.Architecture.ServiceResidentEnrollOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentWipe

theorem Failure.observed {x st d j xs tag n t} (a : Failure x st d j xs tag n t) :
    ∃ w s, t.cleaned x = some (w,s) ∧ s.out = some (0xf4,0x11) ∧
      Scrub.ram (ServicePilotLiveDecode.bytes w) s.stores =
        ServiceResidentWipe.wipe resident (ServicePilotLiveDecode.bytes w) ∧
      Cleared (Scrub.ram (ServicePilotLiveDecode.bytes w) s.stores) := by
  obtain ⟨w,eq,_,cert⟩ := a.wipe
  have exec := cert.steps false
  exact ⟨w,_,eq,exec.output.2.1,exec.cleared⟩

private theorem same_terminal {x ie st d n m t u}
    (a : Timeline x ie st d n t) (b : Timeline x ie st d m u) : t = u := by
  have eq := (a.exact m).mp ⟨u,b.actual,b.done⟩
  subst m
  exact Option.some.inj (a.actual.symm.trans b.actual)

theorem Failure.not_started {x st d j xs tag n t ram h v}
    (a : Failure x st d j xs tag n t) (b : Started ram x st d h v) : False := by
  obtain ⟨w,eq,_⟩ := a.wipe
  rw [same_terminal (a.clock false) (b.clock false)] at eq
  cases eq

theorem Started.unique {ram ram2 x st d h v g u}
    (a : Started ram x st d h v) (b : Started ram2 x st d g u) : h = g ∧ v = u := by
  exact ⟨same_header a.valid b.valid a.tape b.tape,
    State.header.inj (same_terminal (a.clock false) (b.clock false))⟩

#print axioms Failure.observed
#print axioms Failure.not_started
#print axioms Started.unique

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
