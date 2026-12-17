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

theorem prior {origin ie u w irq n s t} (p : Refill.drive origin ie u w irq n s = some t) :
    drive origin ie u w irq n (latch s) = some (latch t) := by
  induction n generalizing s with
  | zero => rw [Refill.drive] at p; cases p; rfl
  | succ n ih =>
    rw [Refill.drive] at p
    have same : latch s = .prior s := by
      cases s with
      | read a =>
        cases a with
        | active v =>
          by_cases pc : v.pc = 0x11ec40
          · rw [Refill.halt (show Refill.Final (.read (.active v)) from pc)] at p
            contradiction
          · rw [latch, ite_eq_right pc]
        | _ => rfl
      | prior _ => rfl
    rw [same, drive, tick]
    cases h : Refill.tick origin ie u w irq s with
    | none => rw [h] at p; contradiction
    | some q => rw [h] at p; exact ih (s := q) p

theorem scan {n s t} (p : Advance.run n s = some t) (origin : XSt) (ie : Bool)
    (u w : Status) (irq : Mask.Supply) (io : Channels) :
    drive origin ie u w irq n (route io s) = some (route io t) := by
  induction n generalizing s with
  | zero => rw [Advance.run] at p; cases p; rfl
  | succ n ih =>
    rw [Advance.run] at p
    have same : route io s = .scan io s := by
      cases s with
      | gate v =>
        by_cases pc : v.pc = 0x11e5ad
        · rw [Advance.step, Gate.step, ite_eq_left (show Gate.exit v.pc from Or.inr pc)] at p
          contradiction
        · rw [route, ite_eq_right pc]
      | _ => rfl
    rw [same, drive, tick]
    cases h : Advance.step s with
    | none => rw [h] at p; contradiction
    | some q => rw [h] at p; exact ih (s := q) p

#print axioms prior
#print axioms scan

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
