import FormLang.Architecture.ServiceResidentDeclineReturn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open ServiceResidentWipe ServiceResidentBus

/-- Close the fixed 64-bit failure return using its certified cleanup mapping. -/
theorem failed_end {x : XSt} {st d : Status} {s v : S}
    (path : Mask.Trail st d 9 s v) (out : Mask.Returned x v)
    (map : ServiceResidentBus.Certified (machine v) 0x1003da false 20523)
    (f : Mask.Supply) : Done.End x st d f s 9 v false := by
  have p : Done.Flow st d f 9 s v := .cpu (.cpu path)
  have m : ServiceResidentBus.Certified (machine v) 0x1003da false (Scrub.cost false) := map
  have c := m.steps false
  obtain ⟨_,port,z,df,ie,words⟩ := c.output
  exact ⟨p.clock (.inl out.pc),out.pc,out.zero,out.regs,m,
    fun _ => Done.link (Done.active_run p.run) (Done.cleaned out.pc m).1,
    port,c.cleared.1,c.cleared.2,⟨z,df,ie⟩,words⟩

theorem cleanup {x : XSt} {st d : Status} {s v : S} {f : Mask.Supply}
    (e : Done.End x st d f s 9 v false) (ie : Bool) :
    Done.runAt x ie st d f 20532 (Done.hand ie s) = some (.scrub v (Done.last v false)) ∧
    Done.Terminal (.scrub v (Done.last v false)) := by
  exact ⟨e.terminal ie, fun h => by cases e.out.symm.trans h⟩

#print axioms failed_end
#print axioms cleanup
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
