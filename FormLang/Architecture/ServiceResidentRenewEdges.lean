import FormLang.Architecture.ServiceResidentRenewClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem drive_prior {origin ie st d irq k s t}
    (h : Notify.drive origin ie st d irq k s = some t) :
    drive origin ie st d irq k (latch s) = some (latch t) := by
  induction k generalizing s with
  | zero => rw [Notify.drive] at h; cases h; rfl
  | succ k ih =>
    rw [Notify.drive] at h
    cases hs : Notify.tick origin ie st d irq s with
    | none => rw [hs] at h; contradiction
    | some u =>
      have unchanged : latch s = s := by
        cases s with
        | shared => rfl
        | send v =>
          rw [latch]
          split
          next pc =>
            have stop : Notify.exit v.pc := Or.inl pc
            rw [Notify.tick, Notify.step, ite_eq_left stop] at hs
            contradiction
          next => rfl
      rw [hs] at h
      rw [drive, unchanged, tick, hs]
      exact ih (s := u) h

theorem post_run (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply)
    (k : Nat) (s : Done.State) : drive origin ie st d irq k (Notify.post s) =
      (Done.runAt origin ie st d irq k s).map Notify.post := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [drive, Done.runAt, tick, Notify.post, Notify.tick, Advance.tick, Refusal.step]
    cases Done.stepAt origin ie st d irq s with
    | none => rfl
    | some u => exact ih u

theorem drive_post {origin ie st d irq k s t}
    (h : Done.runAt origin ie st d irq k s = some t) :
    drive origin ie st d irq k (Notify.post s) = some (Notify.post t) := by
  rw [post_run, h]; rfl

#print axioms drive_prior
#print axioms post_run
#print axioms drive_post

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
