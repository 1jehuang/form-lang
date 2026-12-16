import FormLang.Architecture.ServiceResidentPacketBranch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

theorem command {x : XSt} {i} (t : Text x.m.mem) (hi : i < 16) (base : x.r 1 = data i) :
    ∃ y : XSt, Trail i 3 ⟨0x11e62b,x⟩ (branch (mode x i ≤ 1) 0x11e63a y) ∧
      y.r 8 = mode x i ∧ ∀ r, r ≠ 8 → y.r r = x.r r := by
  have addr : atReg x 1 8 = data i + 8 := by
    rw [atReg,base,Nat.mod_eq_of_lt (by unfold data; omega)]
  let u := readByte x 8 (data i + 8)
  have a := Packet.fire (i := i) (x := x) (at_11e62b t) (by decide) (by decide)
    (show atReg x 1 8 = start i + 11 by rw [addr]; unfold data Admission.start; omega)
  change Trail i 1 ⟨0x11e62b,x⟩ ⟨0x11e630,readByte x 8 (atReg x 1 8)⟩ at a
  rw [addr] at a
  have val : u.r 8 = mode x i := rfl
  have small : u.r 8 % 256 = mode x i := by
    rw [val,mode,Nat.mod_eq_of_lt (octet_lt x (data i + 8))]
  let y := Gate.cmp u (mode x i) 1
  have b := Packet.fire (i := i) (x := u) (at_11e630 t) (by decide) (by decide) trivial
  change Trail i 1 ⟨0x11e630,u⟩ ⟨0x11e634,Gate.cmp u (u.r 8 % 256) 1⟩ at b
  rw [small] at b
  have c := Packet.fire (i := i) (x := y) (at_11e634 t) (by decide) (by decide) trivial
  change Trail i 1 ⟨0x11e634,y⟩ ⟨if y.cf || y.zf then 0x11e63a else 0x11e805,y⟩ at c
  have flags : (y.cf || y.zf) = true ↔ mode x i ≤ 1 := by
    change (decide (mode x i < 1) || decide (mode x i = 1)) = true ↔ _
    simp only [Bool.or_eq_true,decide_eq_true_eq]; omega
  simp only [flags] at c
  refine ⟨y,(a.join b).join c,val,?_⟩
  intro r hr
  change (if r = 8 then mode x i else x.r r) = x.r r
  exact ite_eq_right hr

#print axioms command

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
