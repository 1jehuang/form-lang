import FormLang.Architecture.ServiceResidentDeclineFrames
import FormLang.Architecture.ServiceResidentDeclineView
import FormLang.Architecture.ServiceResidentDeclineSequence

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open ServiceResidentWipe ServiceResidentBus
open Nonce.Shared (blend)

/-- At a post-refusal cut of the fixed 64-bit projection, installing traffic
preserves the wipe prefix and supplies the source for surviving bytes. -/
theorem actual_erasure {ram cpu plan x st d f ie n s v k t}
    (boot : Startup.Run ram cpu plan x) (path : Mask.Trail st d n s v)
    (pc : v.pc = 0x1003da) (fixed : Enroll.Fabric.Fixed x s)
    (map : ServiceResidentBus.Certified (machine v) 0x1003da false 20523)
    (run : Done.runAt x ie st d f k (Done.hand ie s) = some t) (q : List Pulse) :
    let u := Done.Bus.install (Nonce.Shared.traffic x q).1 t
    (Done.Bus.erased u).reverse = (writes resident).take (Done.Bus.erased u).length ∧
    (Done.Bus.erased u).length ≤ 10243 ∧
    Done.Bus.memory u = partialWipe resident (Done.Bus.source u) (Done.Bus.erased u).length := by
  dsimp only
  rw [(Done.Bus.effect _ t).2.2.2.2]
  obtain ⟨_, install, pref, bound, mem⟩ := post_frame boot path pc fixed map run
  refine ⟨pref, bound, ?_⟩
  rw [install, Done.Bus.source_install, mem]
  funext a
  by_cases h : Safe a
  · simp only [partialWipe, erase_exact, blend, ite_eq_left h]
  · rw [(prefix_bounds Return.wipeCode _ _).2 a (mt safe_write h)]
    simp only [blend, ite_eq_right h]

#print axioms actual_erasure
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
