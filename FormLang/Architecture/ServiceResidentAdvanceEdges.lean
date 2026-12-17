import FormLang.Architecture.ServiceResidentAdvanceClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem drive_wire {origin ie st d irq k s t}
    (h : Refusal.run origin ie st d irq k s = some t) :
    drive origin ie st d irq k (latch s) = some (latch t) := by
  induction k generalizing s with
  | zero => rw [Refusal.run] at h; cases h; rfl
  | succ k ih =>
    rw [Refusal.run] at h
    cases hs : Refusal.step origin ie st d irq s with
    | none => rw [hs] at h; contradiction
    | some u =>
      have wire : latch s = .wire s := by
        cases s with
        | ack z =>
          rw [latch]
          split
          next stop =>
            have exit : Echo.exit z.pc := Or.inr stop
            rw [Refusal.step, Echo.step, ite_eq_left exit] at hs
            contradiction
          next => rfl
        | _ => rfl
      rw [hs] at h
      rw [wire, drive, tick, hs]
      exact ih (s := u) h

theorem drive_scan {k s t} (h : run k s = some t) (origin : XSt) (ie : Bool)
    (st d : Status) (irq : Mask.Supply) (z : Echo.S) :
    drive origin ie st d irq k (.scan z s) = some (.scan z t) := by
  induction k generalizing s with
  | zero => rw [run] at h; cases h; rfl
  | succ k ih =>
    rw [run] at h
    cases hs : step s with
    | none => rw [hs] at h; contradiction
    | some u =>
      rw [hs] at h
      rw [drive, tick, hs]
      exact ih (s := u) h

#print axioms drive_wire
#print axioms drive_scan

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
