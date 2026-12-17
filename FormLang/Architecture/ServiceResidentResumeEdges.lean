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

private theorem live {origin ie u w irq s r}
    (h : Repeat.tick origin ie u w irq s = some r) : latch s = .prior s := by
  have nf : ¬ Repeat.Final s := fun e => by rw [Repeat.halt e] at h; contradiction
  cases s with
  | issue io q =>
    change ¬ Issue.exit q.pc at nf
    rw [latch, ite_eq_right (fun e => nf (.inr e)), ite_eq_right (fun e => nf (.inl e))]
  | _ => rfl

theorem prior {origin ie u w irq n s t} (p : Repeat.drive origin ie u w irq n s = some t) :
    drive origin ie u w irq n (latch s) = some (latch t) := by
  induction n generalizing s with
  | zero =>
    rw [Repeat.drive] at p
    cases p
    rfl
  | succ n ih =>
    rw [Repeat.drive] at p
    cases h : Repeat.tick origin ie u w irq s with
    | none => rw [h] at p; contradiction
    | some r =>
      rw [h] at p
      rw [drive, live h, tick, h]
      exact ih (s := r) p

#print axioms prior

theorem stage {origin ie u w irq n s t io} (p : Transfer.drive n s = some t) :
    drive origin ie u w irq n (.stage io s) = some (.stage io t) := by
  induction n generalizing s with
  | zero =>
    rw [Transfer.drive] at p
    cases p
    rfl
  | succ n ih =>
    rw [Transfer.drive] at p
    cases h : Transfer.advance s with
    | none => rw [h] at p; contradiction
    | some r =>
      rw [h] at p
      rw [drive, tick, h]
      exact ih (s := r) p

#print axioms stage

theorem answer {origin ie u w irq n s t io} (p : Answer.run n s = some t) :
    drive origin ie u w irq n (.answer io s) = some (.answer io t) := by
  induction n generalizing s with
  | zero =>
    rw [Answer.run] at p
    cases p
    rfl
  | succ n ih =>
    rw [Answer.run] at p
    cases h : Answer.step s with
    | none => rw [h] at p; contradiction
    | some r =>
      rw [h] at p
      rw [drive, tick, h]
      exact ih (s := r) p

#print axioms answer

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
