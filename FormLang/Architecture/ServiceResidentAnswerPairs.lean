import FormLang.Architecture.ServiceResidentAnswerComposition
import FormLang.Architecture.ServiceResidentAnswerLoop

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)
/-- Iterate over pairs, not bytes of an enumerated owner. Counter, flags
and all instruction fetches belong to the same live execution. -/
theorem pairs {i : Nat} {x : XSt} (hi : i < 16) (start : Cursor x i 0)
    (j : Nat) (hj : j ≤ 135) :
    ∃ y : XSt, Slice i 5 (5*j) ⟨0x11e830,x⟩ ⟨loopPC j,y⟩ ∧ Cursor y i j := by
  induction j with
  | zero => exact ⟨x,.nil,start⟩
  | succ j ih =>
    obtain ⟨v,first,c⟩ := ih (by omega)
    obtain ⟨u,last,cu⟩ := iteration hi hj c
    have pc : loopPC j = 0x11e830 := ite_eq_right (by omega : j ≠ 135)
    rw [pc] at first
    rw [Nat.mul_succ]
    exact ⟨u,first.join last,cu⟩

#print axioms pairs

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
