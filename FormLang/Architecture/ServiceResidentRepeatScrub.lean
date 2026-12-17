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
open ServiceResidentWipe

/-- Every scrub cut after the two serial guard steps and eleven recovery steps. -/
theorem Decision.wipe_at {ram origin f nonce i count bank v sel e last xs u w n t}
    (h : Decision ram origin f nonce i count bank v sel e last xs u w n t)
    (full : count = 2^64-1) (ie : Bool) (u' w' : Status) (irq : Mask.Supply)
    (j : Nat) (le : j ≤ 20523) :
    ∃ a z, drive origin ie u' w' irq (13+j) (.issue (channels v) (Packet.entry sel)) =
      some (.failed (.post (.scrub a z))) ∧ a.reads = v.reads ∧ a.rx = v.rx ∧
      a.sent = v.sent ∧ a.base.m.mem = sel.m.mem ∧
      Admission.Holds bank (machine a) ∧ Controller.CleanStage (machine a) ∧
      Scrub.Prefix resident (bytes (machine a)) j z ∧ (j < 20523 → z.out = none) ∧
      (j ≤ 10256 → z.probes = []) ∧ (10256 ≤ j → z.stores = (writes resident).reverse) := by
  cases h with
  | ready _ lt _ _ _ => exact (Nat.ne_of_lt lt full).elim
  | exhausted _ _ overflow recov held clean =>
    obtain ⟨z,ran,cut⟩ := (recov.again u' w').wipe_at ie irq j le
    refine ⟨_,z,?_,recov.reads,recov.rx,recov.sent,recov.mem.trans overflow.memory,held,clean,cut⟩
    rw [show 13+j = 2+(11+j) from Nat.add_assoc 2 11 j]
    exact link (packet overflow.guard origin ie u' w' irq (channels v)) (failed ran)

#print axioms Decision.wipe_at
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
