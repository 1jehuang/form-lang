import FormLang.Architecture.ServiceResidentPacketBranch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

theorem serial {x : XSt} (t : Text x.m.mem) (i : Nat) (fit : x.m.mem 0x11b400 < 2^64) :
    ∃ y : XSt, Trail i 2 (entry x)
      ⟨if x.m.mem 0x11b400 = 2^64-1 then 0x11e77c else 0x11e5bb,y⟩ ∧ y.r = x.r := by
  have addr : seqAddr (0x11e5ad + 8) = 0x11b400 := by decide
  let y := Gate.cmp (touch x 0x11b400) (x.m.mem 0x11b400 % 2^64) (2^64-1)
  have a := Packet.fire (i := i) (x := x) (at_11e5ad t) (by decide) (by decide) addr
  simp only [act, addr] at a
  have ty : Text y.m.mem := t
  have b := Packet.fire (i := i) (x := y) (at_11e5b5 ty) (by decide) (by decide) trivial
  have flag : y.zf = true ↔ x.m.mem 0x11b400 = 2^64-1 := by
    change decide (x.m.mem 0x11b400 % 2^64 = 2^64-1) = true ↔ _
    rw [Nat.mod_eq_of_lt fit, decide_eq_true_eq]
  change Trail i 1 ⟨0x11e5b5,y⟩ ⟨if y.zf then 0x11e77c else 0x11e5bb,y⟩ at b
  simp only [flag] at b
  exact ⟨y,Trail.join a b,rfl⟩

#print axioms serial

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
