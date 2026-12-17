import FormLang.Architecture.ServiceResidentReclaimClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)

private def advance := execL [.lea 3 3 0, .movR 14 11, .zero 13,
  .subR 14 0, .cmovb 14 13, .movR 11 14]

private theorem advance_slice (x : XSt) (i : Nat) :
    Slice (20+11*i) 15 x 11 (advance x) 7 := by
  refine .cons (i := .lea 3 3 0) rfl (r := 16) rfl (quiet rfl ?_) ?_
  · intros; omega
  refine .cons (i := .movR 14 11) rfl (r := 17) rfl (quiet rfl ?_) ?_
  · intros; omega
  refine .cons (i := .zero 13) rfl (r := 18) rfl (quiet rfl ?_) ?_
  · intros; omega
  refine .cons (i := .subR 14 0) rfl (r := 19) rfl (quiet rfl ?_) ?_
  · intros; omega
  refine .cons (i := .cmovb 14 13) rfl (r := 20) rfl (quiet ?_ ?_) ?_
  · exact (fun t : XSt => show (exec1 (.cmovb 14 13) t).m.mem = t.m.mem from by
      cases t with | mk m cf zf df => cases cf <;> rfl) _
  · intros; omega
  refine .cons (i := .movR 11 14) rfl (r := 21) rfl (quiet rfl ?_) ?_
  · intros; omega
  exact .cons (i := .jmp (-10)) rfl (r := 11) rfl (quiet rfl (by intros; omega)) .nil

theorem increment {x : XSt} {i : Nat} (h : Cursor x i) (lt : i < 256) :
    ∃ y, Slice (20+11*i) 15 x 11 y 7 ∧ Cursor y (i+1) := by
  refine ⟨advance x, advance_slice x i, ?_⟩
  let n := 256-(i+1)
  have hn : n < W := by unfold n; omega
  have left : x.r 11 = n+1 := by rw [h.left]; unfold n; omega
  have one := h.one
  have ptr := h.ptr
  unfold XSt.r at left one ptr
  have facts : Stable x (advance x) ∧ (advance x).r RSP = x.r RSP ∧
      (advance x).r 15 = x.r 15 ∧ (advance x).r 0 = 1 ∧ (advance x).r 10 = x.r 10 ∧
      (advance x).r 3 = 0x11b900/8 + (i+1) ∧ (advance x).r 11 = n := by
    simp [advance, execL, exec1, x86_add, XSt.set, XSt.r, X86.upd, one, ptr, left,
      wr_nat hn, RSP, Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨s, sp, gp, a, z, p, l⟩ := facts
  refine ⟨gp.trans h.gp, a, z.trans h.zero, p, l, fun j hj => s.hit (h.hot j hj), ?_⟩
  intro j hj
  rw [sp]
  exact s.hit (h.pop j hj)

#print axioms increment

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
