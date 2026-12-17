import FormLang.Architecture.ServiceResidentTransmit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResidentPacked (write byte_write)
open Sys.KResident (putLE putLE_length)

private theorem sameDigits (w a b : Nat) :
    a % 256^w = b % 256^w ↔ putLE w a = putLE w b := by
  induction w generalizing a b with
  | zero => simp [putLE, Nat.mod_one]
  | succ w ih =>
    rw [Nat.pow_succ', Nat.mod_mul, Nat.mod_mul (x := b), putLE, putLE,
      List.cons.injEq, ← ih, ← UInt8.toNat_inj]
    change _ ↔ a % 256 = b % 256 ∧ _
    omega

theorem filled (x : XSt) {p : Nat} (align : p % 8 = 0) {bs : List UInt8}
    (len : bs.length = 8) (v : Nat) :
    ((write x p bs).m.mem p % 2^64 = v % 2^64 ↔ bs = putLE 8 v) := by
  have packed : putLE 8 ((write x p bs).m.mem p) = bs := by
    apply List.ext_getElem (by rw [putLE_length, len])
    intro i hi hb
    have d := Transmit.digit (write x p bs).m.mem align (show i < 8 by omega)
    rw [List.getElem?_eq_getElem hi, Option.getD_some] at d
    rw [← d, ← UInt8.toNat_inj, ← byte_write x p bs i hb]
    simp [Prime.image, byte, cell, Isa.getB]
  exact (sameDigits 8 _ v).trans (by rw [packed])

#print axioms filled
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
