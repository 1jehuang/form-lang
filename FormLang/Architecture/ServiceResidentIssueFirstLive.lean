import FormLang.Architecture.ServiceResidentIssueTurns
import FormLang.Architecture.ServiceResidentIssueCost
import FormLang.Architecture.ServiceResidentGateFirst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)
open Sys.KReady.Progress (Drain drain_play maskFlag)
open Controller (Live intake load Measured receipts Terminal)

/-- The actual first return and settlement in the fixed 64-bit resident projection.
The bounds count projected steps, not hardware cycles or C execution. -/
theorem Completion.head {ram f h origin x b bs es u z rs xs a k}
    (d : Completion ram f h origin x b bs es u z rs xs a k) {e tail}
    (eq : (play h.start b).entries = e::tail) :
    ∃ c : Call, ∃ w q r n s t y v out j more, xs = w::more ∧ c.owner = e.frame.owner ∧
      c.probes = e.frame.owner+1 ∧
      Sys.KReady.X64.Native (Scheduler.enter .probe x) r q c.cost (22+16*c.probes) ∧
      r.m.mem (r.r RSP) = 0x11e550 ∧ Gate.Accepted (exec1 .ret r) w e.frame.owner ∧
      Settled ram f h.nonce n s t (tail.map Entry.frame) w e y v out j ∧
      73 ≤ 23 + 16*c.probes + elapsed w e ∧ 23 + 16*c.probes + elapsed w e ≤ 406 := by
  obtain ⟨r,_,_,_,_,_,_,_,_,_,hr,_,hx,_,_,sw,_⟩ := d.path
  have rounds := d.rounds
  rw [hr] at rounds
  rw [hx]
  have steps := sw.steps
  generalize receipts _ _ _ = ops at steps
  generalize hits : r.hits = calls at steps
  rw [eq] at steps
  cases steps with
  | hit _ _ owner ret _ paid _ =>
    obtain ⟨q,cpu,native,ra,accepted⟩ := ret
    have dist := Gate.distance rounds hits
    obtain ⟨lo,hi⟩ := Gate.probes rounds hits
    obtain ⟨minTime,maxTime,_⟩ := duration paid.issue
    exact ⟨_,_,q,cpu,_,_,_,_,_,_,_,_,rfl,owner,by rw [dist,owner],native,ra,accepted,
      paid,by omega,by omega⟩

#print axioms Completion.head

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
