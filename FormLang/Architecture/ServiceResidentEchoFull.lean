import FormLang.Architecture.ServiceResidentEchoSpine
import FormLang.Architecture.ServiceResidentEchoAccept
import FormLang.Architecture.ServiceResidentEchoAccepted
import FormLang.Architecture.ServiceResidentEchoCases
import FormLang.Architecture.ServiceResidentEchoUnique

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (Follows)

/-- Acceptance in the fixed 64-bit resident projection constrains only the received record. -/
theorem Outcome.accepts {v st d i r out j l pass n t}
    (a : Outcome v st d i r out j l pass n t) (h : Ready (source v out)) :
    pass = true ↔ Follows d r (Traffic.receive (record (source v out) fields)) ∧
      ∃ m, Traffic.Walk st i (Traffic.receive (record (source v out) fields)) m true
        (Traffic.receive (record (source v out) fields)) := by
  constructor
  · intro e
    subst pass
    obtain ⟨_, src, walk⟩ := a.plan.accepted
    exact ⟨src, j, walk⟩
  · rintro ⟨src, m, walk⟩
    obtain ⟨_, p⟩ := accept src walk
    obtain ⟨_, b⟩ := p.execute h
    exact (a.unique b).2.2.2.2

#print axioms Outcome.accepts

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
