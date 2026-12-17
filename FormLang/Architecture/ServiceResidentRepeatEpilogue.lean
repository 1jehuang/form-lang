import FormLang.Architecture.ServiceResidentRepeatBatch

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

theorem epilogue {origin x st d i r out v} (c : Code x.m.mem)
    (a : Refusal.Recovery origin x st d i r out v) (ie : Bool) (k : Nat) (le : k ≤ 9) :
    ∃ t : S, t.base.m.mem = x.m.mem ∧ t.reads = i ∧ t.rx = r ∧ t.sent = out ∧
      ∀ (u w : Status) (g : Mask.Supply), Refusal.run origin ie u w g (2+k) (.fault i r out ⟨0x11e77c,x⟩) =
        some (.post (Done.hand ie t)) := by
  obtain ⟨t, trail, _, effects⟩ := a.return_at ie k le
  exact ⟨t, Refusal.return_mem c trail le, effects⟩

#print axioms epilogue

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
