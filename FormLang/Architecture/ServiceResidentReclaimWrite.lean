import FormLang.Architecture.ServiceResidentReclaimClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

theorem write {x : XSt} {i : Nat} (h : Cursor x i) (lt : i < 256) :
    ∃ y, Slice (16+11*i) 11 x 15 y 4 ∧ Cursor y i := by
  let t := exec1 (.test 11) x
  let u := exec1 (.leaS 14 15 3) t
  have addr : x.r 15 + 8*x.r 3 = address i := by
    rw [h.gp, h.ptr]; unfold address; omega
  have st : exec1 (.st 14 10) u = Dispatch.Low.put
      (touch (t.set 14 (address i)) (address i)) (address i) 0 := by
    change exec1 (.st 14 10) (t.set 14 (x.r 15 + 8*x.r 3)) = _
    rw [addr, Dispatch.Low.store t 10 _ (h.hot i lt)]
    rw [show (t.set 14 (address i)).r 10 = 0 from h.zero]
  refine ⟨exec1 (.st 14 10) u, ?_, ?_⟩
  · refine .cons (i := .test 11) rfl (r := 12) rfl (quiet rfl (by intros; omega)) ?_
    refine .cons (i := .jz 10) rfl (r := 13) ?_ (quiet rfl (by intros; omega)) ?_
    · simp [next, exec1, h.left, show 256-i ≠ 0 by omega]
    refine .cons (i := .leaS 14 15 3) rfl (r := 14) rfl (quiet rfl (by intros; omega)) ?_
    refine .cons (i := .st 14 10) rfl rfl ?_ .nil
    change Change _ u (exec1 (.st 14 10) u)
    rw [st]
    intro j _
    change X86.upd x.m.mem (address i) 0 (address j) = _
    unfold X86.upd address
    split <;> split <;> first | rfl | omega
  · rw [st]
    exact ⟨h.gp, h.one, h.zero, h.ptr, h.left, h.hot, h.pop⟩

#print axioms write

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
