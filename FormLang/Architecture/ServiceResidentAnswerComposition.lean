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
variable {i a m n : Nat} {s t u : S}

theorem Slice.join (p : Slice i a m s t) (q : Slice i (a+m) n t u) :
    Slice i a (m+n) s u := by
  induction p with
  | nil => rw [Nat.zero_add]; exact q
  | @cons a m s v t step move rest ih =>
    rw [Nat.succ_add]
    exact .cons step move (ih (by rw [show a+1+m = a+(m+1) by omega]; exact q))

theorem Slice.trail (p : Slice i a n s t) : Trail i n s t := by
  induction p with
  | nil => rfl
  | @cons a n s v t first _ _ ih =>
    rw [Nat.add_comm]
    exact first.join ih

theorem Slice.out (p : Slice i a n s t) {b : XSt} (eq : s.cpu.m.mem = partialRAM b i a) :
    t.cpu.m.mem = partialRAM b i (a+n) ∧ t.cpu.r 6 = s.cpu.r 6 ∧ t.cpu.r 8 = s.cpu.r 8 := by
  induction p with
  | nil => exact ⟨eq,rfl,rfl⟩
  | @cons a n s v t _ move _ ih =>
    obtain ⟨e,h,g⟩ := ih (move.mem b eq)
    rw [show a+(n+1) = a+1+n by omega]
    exact ⟨e,h.trans move.tag,g.trans move.value⟩

theorem Slice.cut (p : Slice i a n s t) {k : Nat} (le : k ≤ n) :
    ∃ v, Slice i a k s v ∧ Slice i (a+k) (n-k) v t := by
  induction p generalizing k with
  | nil =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨_,.nil,.nil⟩
  | @cons a n s v t step move rest ih =>
    cases k with
    | zero => exact ⟨_,.nil,.cons step move rest⟩
    | succ k =>
      obtain ⟨z,left,right⟩ := ih (Nat.le_of_succ_le_succ le)
      rw [Nat.succ_sub_succ_eq_sub,show a+k.succ = a+1+k by omega]
      exact ⟨z,.cons step move left,right⟩

#print axioms Slice.join
#print axioms Slice.trail
#print axioms Slice.out
#print axioms Slice.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
