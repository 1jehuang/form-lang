import FormLang.Architecture.ServiceResidentPacketFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

/-- Data operand address in `act`, not the extent of its backing memory cell. -/
def address (s : S) (op : Op) (k : Nat) : Option Nat := match op with
  | .serial => some (seqAddr (s.pc+k))
  | .tag => some (atReg s.cpu 1 0x11c100)
  | .high => some (atReg s.cpu 1 0x11c102)
  | .low => some (atReg s.cpu 1 0x11c101)
  | .sizeHi => some (atReg s.cpu 8 0x11c10e)
  | .sizeLo => some (atReg s.cpu 8 0x11c10d)
  | .readMode => some (atReg s.cpu 1 8)
  | _ => none

theorem confined {i s op k a} (ok : Safe i s) (f : fetch s.cpu.m.mem s.pc = some (op,k))
    (rd : address s op k = some a) :
    (op = .serial ∧ a = 0x11b400) ∨ (op ≠ .serial ∧
      (a = start i ∨ a = start i + 1 ∨ a = start i + 2 ∨ a = start i + 11 ∨
       a = start i + 13 ∨ a = start i + 14)) := by
  have p := ok.permit f
  cases op <;> simp only [address, reduceCtorEq, Option.some.injEq] at rd
  all_goals simp only [Permit] at p; simp [← rd, p]

theorem apart {i j a : Nat} (ne : i ≠ j) (h : start i ≤ a ∧ a < start i+271) :
    ¬(start j ≤ a ∧ a < start j+271) := by
  unfold Admission.start at *
  omega

#print axioms confined
#print axioms apart

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
