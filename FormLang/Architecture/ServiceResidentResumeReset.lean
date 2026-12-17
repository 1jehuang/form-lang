import FormLang.Architecture.ServiceResidentResumeClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)

theorem drive_reset {origin ie u w irq io old n s t} (p : Reclaim.drive n s = some t) :
    drive origin ie u w irq n (finish io old s) = some (finish io old t) := by
  induction n generalizing s with
  | zero =>
    rw [Reclaim.drive] at p
    rw [Option.some.inj p, drive]
  | succ n ih =>
    rw [Reclaim.drive] at p
    cases h : Reclaim.advance s with
    | none => simp [h] at p
    | some v =>
      have ne : s.pc ≠ 0x11ea01 := by
        intro e
        simp [Reclaim.advance, e] at h
      have start : finish io old s = .reset io old s := ite_eq_right ne
      rw [drive, start, tick, h]
      rw [h] at p
      exact ih (s := v) p

#print axioms drive_reset

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
