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

theorem mask {x sel m c} (pick : Scheduler.Pick x sel m c) (sp : x.r RSP = 0x11af90) : x.r 13 = m := by
  obtain ⟨_, ret, _⟩ := pick.call
  obtain ⟨_, _, run, _, rfl⟩ := ret.path
  have live := (Scheduler.entered .probe sp).live
  exact ((run.preserved 13 (by decide)).trans live).symm.trans ret.mask

#print axioms mask

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
