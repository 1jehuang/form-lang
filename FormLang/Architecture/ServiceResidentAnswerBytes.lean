import FormLang.Architecture.ServiceResidentAnswerSlice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

private theorem readPartial {x y : XSt} {i k : Nat} (eq : y.m.mem = partialRAM x i k)
    (a : Nat) : byte y a = byte (write x (base i) (List.replicate (count k) 0)) a := by
  unfold byte
  rw [eq]
  rfl

theorem cleared {x y : XSt} {i k : Nat} (eq : y.m.mem = partialRAM x i k)
    (d : Nat) (hd : d < 271) :
    byte y (base i+d) = if whenZero d ≤ k then 0 else byte x (base i+d) := by
  simp only [readPartial eq, ← count_iff hd]
  split
  · rw [ServiceResidentPacked.byte_write _ _ _ _ (by rwa [List.length_replicate]),
      List.getElem_replicate]
    rfl
  · apply ServiceResidentPacked.byte_write_frame
    rw [List.length_replicate]
    omega

theorem away {x y : XSt} {i k : Nat} (eq : y.m.mem = partialRAM x i k)
    (le : k ≤ 680) (a : Nat) (h : a < base i ∨ base i+271 ≤ a) : byte y a = byte x a := by
  rw [readPartial eq]
  apply ServiceResidentPacked.byte_write_frame
  rw [List.length_replicate]
  have := count_le le
  omega

theorem held {x y : XSt} {i k : Nat} (eq : y.m.mem = partialRAM x i k)
    (le : k ≤ 680) (hi : i < 16) (a : Nat) (h : a < 0x11c100 ∨ 0x11d1f0 ≤ a) :
    y.m.mem a = x.m.mem a := by
  rw [eq, partialRAM]
  exact (ServiceResidentPacked.preserved x i _ hi (by rw [List.length_replicate]; exact count_le le)).frame a h

#print axioms cleared
#print axioms away
#print axioms held

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
