import FormLang.Architecture.ServiceResidentPacketPrice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

private theorem row_size {x f} (a : Admission.Row x f) (h : 12 ≤ f.packet.length) :
    size x f.owner = (f.packet[10]?.getD 0).toNat + 256*(f.packet[11]?.getD 0).toNat := by
  have atByte (j : Nat) (hj : j < f.packet.length) :
      f.packet[j]? = some (octet x (start f.owner + 3 + j)) := by
    simpa only [a.payload] using Admission.read_byte x (start f.owner + 3) f.packet.length j hj
  simp only [atByte 10 (by omega), atByte 11 (by omega), Option.getD_some,
    Admission.octet_nat, size, inner, slotLayout, Admission.start]
  rw [show 0x11c100+271*f.owner+3+10 = 0x11c10d+271*f.owner by omega,
      show 0x11c100+271*f.owner+3+11 = 0x11c10e+271*f.owner by omega]

/-- The scheduled row determines both cost and exit, even for malformed packets. -/
theorem charged {x f} (a : Admission.Row x f) (seq : x.m.mem 0x11b400 < 2^64-1) :
    ticks x f.owner = charge f ∧
    target x f.owner = if f.decode.isNone then 0x11e805 else 0x11e63a := by
  constructor
  · obtain ⟨tagged, len, bound⟩ := row_count a
    rw [len] at bound
    simp only [ticks, ite_eq_right (Nat.ne_of_lt seq), tagged, ne_eq, not_true_eq_false,
      ite_false, len, sized, bound, and_true, charge]
    by_cases short : f.packet.length < 12
    · simp [short, Nat.not_le_of_lt short]
    · have long := Nat.le_of_not_gt short
      simp [short, long, row_size a long]
  · rw [target, ite_eq_right (Nat.ne_of_lt seq)]
    have w := wire a
    cases e : f.decode <;> simp [e] at w <;> simp [w]

#print axioms charged

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
