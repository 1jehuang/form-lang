import FormLang.Architecture.ServiceResidentDeclineWhich
import FormLang.Architecture.ServiceResidentSubmitSegment

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

/-- Invert a search handoff in the fixed 64-bit resident projection. -/
theorem observed {ram cpu plan x ie st d f n s} (boot : Startup.Run ram cpu plan x)
    (path : Done.launch x ie st d f n = some (.active s)) (pc : s.pc = 0x11e4c0) :
    ∃ h p k, Enroll.Started ram x st d h p ∧ Done.Entry ram x h p ∧
      Done.Decision ram x h st d f p k s ∧ n = Enroll.price p.reads h + k := by
  have terminal : Done.Terminal (.active s) := pc
  have matchEnd {m t} (a : Done.Finished x ie st d f m t) : m = n ∧ t = .active s := by
    have eq := ((Done.first path terminal).1 m).mp ⟨t, a.actual, a.done⟩
    subst m
    exact ⟨rfl, Option.some.inj (a.actual.symm.trans path)⟩
  obtain ⟨_, _, _, r⟩ := ServiceResident.Raw.run boot.armed
    (fun _ => ⟨plan.scratch, plan.flags, fun _ => .quiet⟩) st d 0 (by decide)
  have set := Prime.setup boot
  rcases Done.linked boot (Enroll.linked boot set r (Nonce.linked boot set r)) with
    ⟨_, _, _, fail⟩ | ⟨h, p, _, start, _, _, _, entry, result⟩
  · cases (matchEnd (fail ie f)).2
  rcases result f with ⟨_, wait⟩ | ⟨_, _, _, stuck⟩ | ⟨k, t, decision, _, finish⟩
  · obtain ⟨_, run, live⟩ := wait ie n
    rw [path] at run
    cases run
    exact False.elim (live terminal)
  · exact False.elim ((stuck ie).2.2 n _ path terminal)
  obtain ⟨time, state⟩ := matchEnd (finish ie)
  unfold Done.finalState at state
  split at state
  · contradiction
  · rename_i live
    cases state
    exact ⟨h, p, k, start, entry, decision, by simpa [Done.extra, live] using time.symm⟩

#print axioms observed

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
