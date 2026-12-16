import FormLang.Architecture.ServiceResidentPacketRun
import FormLang.Architecture.ServiceResidentPacketArithmetic

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
/-- A malformed row uses the rejection path. Only sequence exhaustion goes
to the separate failed-return site. -/
def branch (ok : Prop) [Decidable ok] (pc : Nat) (x : XSt) : S :=
  ⟨if ok then pc else 0x11e805,x⟩

theorem Trail.yes {i n s x pc} {p : Prop} [Decidable p]
    (a : Trail i n s (branch p pc x)) (h : p) : Trail i n s ⟨pc,x⟩ := by
  rw [branch,ite_eq_left h] at a
  exact a

theorem Trail.no {i n s x pc} {p : Prop} [Decidable p]
    (a : Trail i n s (branch p pc x)) (h : ¬p) : Trail i n s ⟨0x11e805,x⟩ := by
  rw [branch,ite_eq_right h] at a
  exact a

theorem reg {x : XSt} {r i off : Nat} (eq : x.r r = 271*i) (hi : i < 16)
    (lim : off ≤ 0x11c10e) : atReg x r off = off+271*i := by
  rw [atReg,eq,Nat.mod_eq_of_lt (by omega),Nat.add_comm]

theorem byte_eq {x y : XSt} (h : x.m.mem = y.m.mem) (a : Nat) : byte x a = byte y a := by
  unfold byte; rw [h]

#print axioms Trail.yes
#print axioms Trail.no
#print axioms reg
#print axioms byte_eq

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
