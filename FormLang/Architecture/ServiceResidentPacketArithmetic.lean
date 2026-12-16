import FormLang.Architecture.ServiceResidentPacketDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

theorem octet_lt (x : XSt) (a : Nat) : byte x a < 256 :=
  Nat.mod_lt _ (by decide : 0 < 256^1)

private theorem packed_lt (x : XSt) (a b : Nat) : byte x a + 256 * byte x b < 65536 := by
  have := octet_lt x a
  have := octet_lt x b
  omega

theorem count_lt (x : XSt) (i : Nat) : count x i < 65536 := by
  unfold count outer
  exact packed_lt x _ _

theorem size_lt (x : XSt) (i : Nat) : size x i < 65536 := by
  unfold size inner
  exact packed_lt x _ _

theorem fits {n : Nat} (h : n < 65536) : delta n ≤ 256 ↔ sized n := by
  unfold delta sized
  omega

theorem reduced {n : Nat} (h : sized n) : delta n = n - 12 := by
  unfold sized at h
  unfold delta
  omega

#print axioms octet_lt
#print axioms count_lt
#print axioms size_lt
#print axioms fits
#print axioms reduced

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
