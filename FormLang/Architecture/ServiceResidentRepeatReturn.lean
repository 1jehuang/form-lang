import FormLang.Architecture.ServiceResidentRepeatDecision
import FormLang.Architecture.ServiceResidentRepeatEpilogue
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

/-- Every return cut after serial exhaustion preserves memory and channels. -/
theorem Decision.return_at {ram origin f nonce i count bank v sel e last xs u w n t}
    (h : Decision ram origin f nonce i count bank v sel e last xs u w n t)
    (full : count = 2^64-1) (ie : Bool) (k : Nat) (le : k ≤ 9) :
    ∃ a : S, a.base.m.mem = sel.m.mem ∧ a.reads = v.reads ∧ a.rx = v.rx ∧ a.sent = v.sent ∧
      ∀ (u' w' : Status) (irq : Mask.Supply),
        drive origin ie u' w' irq (4+k) (.issue (channels v) (Packet.entry sel)) =
          some (.failed (.post (Done.hand ie a))) := by
  cases h with
  | ready _ lt _ _ _ => exact False.elim (Nat.ne_of_lt lt full)
  | exhausted _ _ overflow recovery _ _ =>
    obtain ⟨a, mem, reads, rx, sent, run⟩ := epilogue overflow.armed.code recovery ie k le
    refine ⟨a, mem.trans overflow.memory, reads, rx, sent, ?_⟩
    intro u' w' irq
    rw [show 4+k = 2+(2+k) from Nat.add_assoc 2 2 k]
    exact link (packet overflow.guard origin ie u' w' irq (channels v)) (failed (run u' w' irq))

#print axioms Decision.return_at

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
