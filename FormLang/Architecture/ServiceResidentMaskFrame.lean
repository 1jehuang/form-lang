import FormLang.Architecture.ServiceResidentMaskShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Reserved call/IRQ slots and the one packed mask word. No other
word changes in the first-mask projection, including at an idle cut. -/
def Away (a : Nat) : Prop := (a < 0x11af58 ∨ 0x11af90 ≤ a) ∧ a ≠ 0x11afc8

def Keeps (x y : XSt) : Prop := ∀ a, Away a → y.m.mem a = x.m.mem a

theorem Keeps.self (x : XSt) : Keeps x x := fun _ _ => rfl

theorem Keeps.thenKeep {x y z : XSt} (a : Keeps x y) (b : Keeps y z) : Keeps x z :=
  fun p h => (b p h).trans (a p h)

/-- Fields still held before pinning a newly read mask. -/
structure Held (x : XSt) (c : Core) : Prop where
  sp : c.sp = 0x11af90
  bx : c.bx = 0x3fd
  tx : c.r12 = 0x3f8
  bp : c.bp = 0x11afce
  text : Text c.base.m.mem
  idle : c.base.m.mem 0x109000 = 0
  saved : Prologue.Saved x c.base

#print axioms Keeps.thenKeep
#print axioms Held

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
