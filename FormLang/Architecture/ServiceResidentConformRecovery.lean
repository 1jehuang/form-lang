import FormLang.Architecture.ServiceResidentConformInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)

theorem mask_rx {x count st d irq s n t} (r : Renew.Decision x count st d irq s n t) :
    s.rx ≤ t.rx := by
  cases r with
  | refused reason _ _ =>
    cases reason.1 with
    | low _ e => exact Nat.le_of_eq e.symm
    | high _ _ e => rw [e]; exact Nat.le_add_right _ _
    | denied _ _ _ e => rw [e]; exact Nat.le_add_right _ _
  | search pick _ _ => rw [pick.branch.count]; exact Nat.le_add_right _ _
  | stop _ _ reply _ => rw [reply.rx]; exact Nat.le_add_right _ _

theorem abort_rx {ram x h p st d irq k m s n t z}
    (a : Roundtrip.Admit x st d irq p k m s)
    (r : Refill.Outcome ram x h p.index p.count p.bank s st d n (.scrub t z)) :
    p.io.rx ≤ t.rx := by
  have cursor : s.rx = p.io.rx + 2 := by
    cases a with
    | search sent pick _ =>
      cases sent with
      | sent tx => rw [pick.branch.count, tx.rx]
  cases r with
  | abort start bad =>
    rw [bad.ports.2.1]
    refine Nat.le_trans ?_ (Refill.recovery start bad).2.2.2.1
    rw [cursor]
    exact Nat.le_add_right _ _

#print axioms mask_rx
#print axioms abort_rx

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
