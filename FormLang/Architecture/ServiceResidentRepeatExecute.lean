import FormLang.Architecture.ServiceResidentRepeatDecision
import FormLang.Architecture.ServiceResidentRepeatExit
import FormLang.Architecture.ServiceResidentRepeatDecide

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
/-- The next tick after the last successful compare is the first of the
already priced admission trail; no software re-entry or new I/O. -/
theorem Decision.execute {ram origin f nonce i count bank v sel e last xs u w n t} (h : Decision ram origin f nonce i count bank v sel e last xs u w n t)
    (ie : Bool) (u' w' : Status) (irq : Mask.Supply) :
    drive origin ie u' w' irq n (.issue (channels v) (Packet.entry sel)) = some t ∧ Final t := by
  cases h with
  | ready head lt credit same paid =>
    have p := paid.issue.parsed
    have front := packet p.result.path origin ie u' w' irq (channels v)
    rw [p.price,p.dest] at front
    have back := decision paid.issue.path origin ie u' w' irq (channels v)
    have exit := Issue.terminal (Issue.choice sel e)
    have ne : Issue.target (Issue.choice sel e) ≠ 0x11e77c := by
      unfold Issue.exit at exit
      omega
    rw [show branch (channels v) ⟨Issue.target (Issue.choice sel e),_⟩ = _ from
      ite_eq_right ne] at back
    exact ⟨link front back,exit⟩
  | @exhausted tail a empty full overflow recov held clean =>
    have k := fail_closed recov ie u' w' irq
    refine ⟨link (packet overflow.guard origin ie u' w' irq (channels v)) (failed k.1), ?_⟩
    change (Done.last a false).out ≠ none
    rw [k.2.1]; exact nofun

#print axioms Decision.execute

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
