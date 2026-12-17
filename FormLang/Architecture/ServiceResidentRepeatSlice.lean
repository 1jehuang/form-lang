import FormLang.Architecture.ServiceResidentRepeatClock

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

theorem issue_frame {x e y w} (p : Issue.Execution x e y w)
    {z} (g : Gate.Accepted z x e.frame.owner) {k s}
    (h : Issue.drive k (Packet.entry x) = some s) :
    ∀ a, Issue.Away e.frame.owner a → s.cpu.m.mem a = x.m.mem a := by
  have run : Issue.drive (17 + k) (Gate.entry z) = some s := by
    rw [Issue.drive_add, Issue.guard_drive g.path]
    exact h
  exact (p.prefix_memory g run).2 (Nat.le_add_right 17 k)

#print axioms issue_frame

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
