import FormLang.Architecture.ServiceResidentRenewDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Notify (Phase)

/-- Continue a completed NEXT at the live mask reader. This is the same
phase space, and all writes, cursor changes and IRQs still occur only in
the underlying instruction steps. In particular latching costs no tick. -/
def latch : Phase → Phase
  | .send s => if s.pc = 0x11e428 then Notify.post (.active s) else .send s
  | .shared a => .shared a

def tick (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply) (s : Phase) :=
  (Notify.tick origin ie st d irq s).map latch

def drive (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply) :
    Nat → Phase → Option Phase
  | 0,s => some s
  | n+1,s => do drive origin ie st d irq n (← tick origin ie st d irq s)

theorem drive_add (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply)
    (n k : Nat) (s : Phase) : drive origin ie st d irq (n+k) s =
      (drive origin ie st d irq n s).bind (drive origin ie st d irq k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,drive]; rfl
  | succ n ih =>
    rw [Nat.succ_add,drive,drive]
    cases tick origin ie st d irq s with
    | none => rfl
    | some u => exact ih u

theorem append {origin ie st d irq n k s t u}
    (a : drive origin ie st d irq n s = some t) (b : drive origin ie st d irq k t = some u) :
    drive origin ie st d irq (n+k) s = some u := by rw [drive_add,a]; exact b

theorem hand {s : S} (pc : s.pc = 0x11e428) (ie : Bool) :
    latch (.send s) = Notify.post (Done.hand ie s) := by
  rw [latch, ite_eq_left pc, Done.hand, ite_eq_right (by rw [pc]; decide)]

#print axioms drive_add
#print axioms append
#print axioms hand

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
