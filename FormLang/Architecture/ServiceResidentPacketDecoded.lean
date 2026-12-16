import FormLang.Architecture.ServiceResidentPacketResult
import FormLang.Architecture.ServiceResidentPacketBill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

/-- Recover the decoded request at the epoch loop in the fixed resident projection. -/
theorem decoded {x y f q} (row : Admission.Row x f) (seq : x.m.mem 0x11b400 < 2^64-1)
    (a : Result x y f.owner) (ok : f.decode = some q) :
    Loaded x y f.owner ∧ q.owner = y.r 2 ∧ q.epoch = Admission.little 8 y (y.r 1) 8 ∧
    q.input = octet x (data f.owner + 9) ∧
    q.code = Admission.read y (y.r 1+12) (y.r 11) ∧ q.cancel = (y.r 8 == 1) ∧
    q.code.length = y.r 11 := by
  have l := a.loaded (by rw [(charged row seq).2, ok]; rfl)
  have fr : Frame x y := a.path.frame
  have bytes (b n : Nat) : Admission.read y b n = Admission.read x b n := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih => simp only [Admission.read, octet, byte_eq fr.mem, ih]
  have epoch (b n : Nat) : Admission.little 8 y b n = Admission.little 8 x b n := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih => simp only [Admission.little, byte_eq fr.mem, ih]
  have v := (wire row).mp (by rw [ok]; simp)
  rw [← Admission.parsed row, parse, ite_eq_left v] at ok
  cases Option.some.inj ok
  refine ⟨l, l.owner.symm, ?_, rfl, ?_, ?_, ?_⟩
  · rw [l.pointer, epoch]
  · rw [l.pointer, l.length, bytes]
  · rw [l.flag]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt8.toNat_inj, UInt8.toNat_one,
      Admission.octet_nat, mode]
  · rw [l.length, Admission.read_length]

#print axioms decoded

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
