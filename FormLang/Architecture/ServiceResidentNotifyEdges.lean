import FormLang.Architecture.ServiceResidentNotifyClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

theorem drive_prior {origin ie st d irq k s t}
    (h : Advance.drive origin ie st d irq k s = some t) :
    drive origin ie st d irq k (arrive s) = some (arrive t) := by
  induction k generalizing s with
  | zero => rw [Advance.drive] at h; cases h; rfl
  | succ k ih =>
    rw [Advance.drive] at h
    cases hs : Advance.tick origin ie st d irq s with
    | none => rw [hs] at h; contradiction
    | some u =>
      have shared : arrive s = .shared s := by
        cases s with
        | wire => rfl
        | scan z a =>
          cases a with
          | caller v =>
            rw [arrive]
            split
            next stop =>
              have e : Advance.exit v.pc := Or.inl stop
              rw [Advance.tick, Advance.step, ite_eq_left e] at hs
              contradiction
            next => rfl
          | _ => rfl
      rw [hs] at h
      rw [drive, shared, tick, hs]
      exact ih (s := u) h

theorem drive_post {origin ie st d irq k s t}
    (h : Done.runAt origin ie st d irq k s = some t) :
    drive origin ie st d irq k (post s) = some (post t) :=
  drive_prior (Advance.drive_wire (Refusal.post h))

theorem drive_send {st n s t} (h : Trail st n s t) (origin : XSt) (ie : Bool)
    (d : Status) (irq : Mask.Supply) :
    drive origin ie st d irq n (target ie s) = some (target ie t) := by
  induction n generalizing s with
  | zero => rw [show s = t from h, drive]
  | succ n ih =>
    obtain ⟨a,u,hs,r⟩ := h
    have active : s.pc ≠ 0x11e450 := by
      have site := a.code
      unfold Site at site
      omega
    rw [drive, target, ite_eq_right active, tick, hs]
    exact ih r

#print axioms drive_prior
#print axioms drive_post
#print axioms drive_send

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
