import FormLang.Architecture.ServiceResidentPacketDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

theorem parse (x : XSt) (i : Nat) :
    Admission.parse slotLayout x i =
      if valid x i then some ⟨i,Admission.little 8 x (data i) 8,octet x (data i+9),
        Admission.read x (data i+12) (size x i),octet x (data i+8) == 1⟩ else none := by
  simp only [Admission.parse, Admission.octet_nat, valid, tag, Admission.start, sized, count,
    size, mode, data, slotLayout]
  repeat' split
  all_goals first | rfl | grind

theorem wire {x f} (row : Admission.Row x f) : f.decode ≠ none ↔ valid x f.owner := by
  rw [← Admission.parsed row, parse]
  split <;> simp_all

#print axioms parse
#print axioms wire

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
