import FormLang.Architecture.ServiceResidentMaskDefs
import FormLang.Architecture.ServiceResidentRingTable

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

/-- Ordered flag stores in the fixed 64-bit resident projection. -/
def mark (x : XSt) (m : Nat) (k : Nat) : XSt :=
  (List.range k).foldl (fun y i => if Enroll.testBit m i then y.setM (0x600400+32*i) 1 else y) x

theorem mark_zero (x : XSt) (m : Nat) : mark x m 0 = x := rfl

theorem mark_step (x : XSt) (m i : Nat) : mark x m (i+1) =
    if Enroll.testBit m i then (mark x m i).setM (0x600400+32*i) 1 else mark x m i := by
  simp only [mark, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

open Sys.KReady.Progress (maskFlag)

-- Specialize the scheduler's private sweep definitionally to its flag slots.
private def prefixMark (x : XSt) (m : Nat) : Nat → XSt
  | 0 => x
  | i+1 =>
    let u := prefixMark x m i
    match (if maskFlag m i = 0 then none else some 1 : Option Nat) with
    | none => u
    | some v => u.setM (Sys.KReady.X64.addr (Sys.Kernel.rec i + 64)) v

theorem mark_eq (x : XSt) {m : Nat} (fit : m < 2^16) : mark x m 16 = Scheduler.mark x m := by
  have agree (k : Nat) (hk : k ≤ 16) : mark x m k = prefixMark x m k := by
    induction k with
    | zero => rfl
    | succ i ih =>
      have slot : Sys.KReady.X64.addr (Sys.Kernel.rec i + 64) = 0x600400+32*i := by
        unfold Sys.KReady.X64.addr Sys.KReady.X64.base Sys.Kernel.rec Sys.Kernel.TT
        omega
      rw [mark_step, ih (by omega), prefixMark, slot]
      unfold Enroll.testBit maskFlag
      rw [Nat.mod_eq_of_lt (show m < 2^32 by omega), Nat.mod_eq_of_lt (show i < 32 by omega)]
      by_cases h : (m >>> i) &&& 1 = 0 <;>
        simp only [bne_iff_ne, ne_eq, h, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;>
        rfl
  exact agree 16 (by decide)

#print axioms mark_zero
#print axioms mark_step
#print axioms mark_eq

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
