import FormLang.Architecture.ServiceResidentRefill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open Sys.KService (Bank)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}

/-- Only the counter word is needed from the fixed resident projection. -/
theorem meter (p : Permit.Accepted r h.enabled u w irq k s) (small : counter x < e.number) :
    counter (machine s) ≤ e.number := by
  obtain ⟨_,_,⟨view,old⟩,_⟩ := p.cycle.cut (p.cycle.execute false).1
  have eq : ⟨s.reads,s.rx,s.sent,machine s⟩ = view := Option.some.inj old.seen
  subst view
  obtain ⟨_,_,_,_,_,b,_,_,paid,_,_,_,publication,_⟩ := r.visit.receipt.sent.origin.path
  obtain ⟨_,_,delivery⟩ := paid.projected
  have number := delivery.number
  have measured := (paid.measure (Nat.le_of_lt_succ (number ▸ small : counter x < _ + 1))).count
  have same : counter (machine s) = counter (Controller.publish b e.frame.owner) := by
    unfold counter
    rw [← publication.memory]
    exact old.exterior 0x117018 (by unfold Echo.Scratch; omega)
      (by unfold Scheduler.Private; omega) (by unfold Scheduler.GP; omega)
  have frame : counter (Controller.complete b e.frame.owner) = counter (Controller.publish b e.frame.owner) :=
    (Scheduler.advance_frame _).count
  rw [same, ← frame]
  rw [measured]
  exact Nat.le_trans (Nat.add_le_add_left (List.length_filterMap_le _ _) _) small

#print axioms meter
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
