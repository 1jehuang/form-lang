import FormLang.Architecture.ServiceResidentStageCode

/-! The forward packed-byte to zero-extended-qword loop. No source byte
can be supplied by a preceding destination store, including the last byte
of the last slot. The zero branch neither reads a code byte nor touches
RAX. Costs count modeled instructions, not hardware cycles. -/
namespace FormLang.Architecture.ServiceResidentStage
open Backend.X64 Sys.KService Sys.KInvoke
open Scrub.Low (byte)

variable {i k : Nat} {q : Request} {x y : XSt}

/-- No wrapping SIB address, unaligned qword, overlap with the packed
slots, or read into the next slot. The upper bounds are exclusive. -/
theorem Paid.bounds (h : Paid i q x) (j : Nat) (hj : j < q.code.length) :
    let src := x.r 1 + 12 + j
    let dst := 0x11b900 + 8*j
    0x11c100 + 271*i + 15 ≤ src ∧ src < 0x11c100 + 271*(i+1) ∧ src < 0x11d1f0 ∧
    dst % 8 = 0 ∧ dst + 8 ≤ 0x11c100 ∧ dst + 8 ≤ cell src := by
  have := h.slot
  have := h.small
  simp only [h.packet,cell]
  omega

/-- The prefix invariant after exactly `k` stores. Only RAX and RDX are
scratch. Unused destination words keep their original (arbitrary) values. -/
structure Copied (q : Request) (x y : XSt) (k : Nat) : Prop where
  regs : ∀ r, r ≠ 0 → r ≠ 2 → y.r r = x.r r
  keep : ∀ a, a < 0x11b900 ∨ 0x11b900 + 8*k ≤ a → y.m.mem a = x.m.mem a
  words : ∀ j, j < k → y.m.mem (0x11b900 + 8*j) = loadCode q.code j

private theorem load (h : Paid i q x) (c : Copied q x y k) (next : y.r 0 = k)
    (hk : k < q.code.length) :
    byte y (Addr.eval y (.indexed 1 0 12)) = q.code[k].toNat := by
  obtain ⟨_,_,hi,_,_,lo⟩ := h.bounds k hk
  rw [Addr.eval,c.regs 1 (by decide) (by decide),next,Nat.add_right_comm,
    Nat.mod_eq_of_lt (Nat.lt_trans hi (show 0x11d1f0 < W64 by decide))]
  unfold byte
  rw [c.keep _ (.inr (Nat.le_trans (Nat.le_add_right _ 8) lo))]
  exact h.code k hk

private def headPC (k n : Nat) := if k = n then 0x11e6e8 else 0x11e6d2

private theorem iteration (h : Paid i q x) (c : Copied q x y k) (next : y.r 0 = k)
    (hk : k < q.code.length) :
    ∃ z, Trace 0x11e6d2 y (headPC (k+1) q.code.length) z 5 ∧
      Copied q x z (k+1) ∧ z.r 0 = k+1 := by
  let a := Op.exec y 0x11e6d7 (.movzx 2 (.indexed 1 0 12))
  let b := Op.exec a 0x11e6df (.store64 (.scaled 0 0x11b900) 2)
  let d := Op.exec b 0x11e6e3 (.add1 0)
  let z := Op.exec d 0x11e6e6 (.cmp 11 0)
  have small := h.small
  have index : z.r 0 = k+1 := by
    change (y.r 0 + 1) % W64 = _
    rw [next,Nat.mod_eq_of_lt (by unfold W64; omega)]
  have regs (r : Nat) (n : r ≠ 0) (m : r ≠ 2) : z.r r = x.r r := by
    change (if r = 0 then _ else if r = 2 then _ else y.r r) = _
    rw [ite_eq_right n,ite_eq_right m,c.regs r n m]
  have test : z.zf = decide (q.code.length = k+1) := by
    change decide (z.r 11 = z.r 0) = _
    rw [regs 11 (by decide) (by decide),h.len,index]
  have read : a.r 2 = q.code[k].toNat := load h c next hk
  have move : z.m.mem = X86.upd y.m.mem (0x11b900 + 8*k) (loadCode q.code k) := by
    change X86.upd y.m.mem ((8*y.r 0 + 0x11b900) % W64) (a.r 2 % W64) = _
    have := q.code[k].toNat_lt
    rw [next,Nat.add_comm,Nat.mod_eq_of_lt (by unfold W64; omega),read,
      Nat.mod_eq_of_lt (by unfold W64; omega),loadCode,getElem?_pos q.code k hk]
    rfl
  refine ⟨z,.step sites.read rfl (.step sites.write rfl (.step sites.inc rfl
    (.step sites.cmp rfl (.step sites.back ?_ .done)))),⟨regs,?_,?_⟩,index⟩
  · change (if z.zf = false then 0x11e6d2 else 0x11e6e8) = _
    by_cases last : k+1 = q.code.length
    · simp [test,last,headPC]
    · simp [test,last,Ne.symm last,headPC]
  · intro p outside
    rw [move,X86.upd,ite_eq_right (by omega),c.keep _ (by omega)]
  · intro j hj
    rw [move,X86.upd]
    by_cases last : j = k
    · subst j; rw [ite_eq_left rfl]
    · rw [ite_eq_right (by omega),c.words j (by omega)]

private def tested (x : XSt) := Op.exec x 0x11e6ce (.test32 10)

private theorem test (h : Paid i q x) : (tested x).zf = decide (q.code.length = 0) := by
  have := h.small
  simp only [tested,Op.exec,h.test,Nat.mod_eq_of_lt (show q.code.length < 2^32 by omega)]

/-- Every iteration boundary, including the last fall-through, is reached
from the linked test with this exact number of decoded instructions. -/
theorem prefix_run (h : Paid i q x) (pos : q.code.length ≠ 0) (k : Nat) (hk : k ≤ q.code.length) :
    ∃ y, Trace 0x11e6cb x (if k = q.code.length then 0x11e6e8 else 0x11e6d2) y (3+5*k) ∧
      Copied q x y k ∧ y.r 0 = k := by
  induction k with
  | zero =>
    let y := Op.exec (tested x) 0x11e6d2 (.zero 0)
    rw [ite_eq_right (Ne.symm pos)]
    refine ⟨y,.step sites.test rfl (.step sites.skip ?_ (.step sites.init rfl .done)),
      ⟨?_,fun _ _ => rfl,fun _ hj => by omega⟩,rfl⟩
    · change (if (tested x).zf = true then 0x11e6e8 else 0x11e6d0) = 0x11e6d0
      simp [test h,pos]
    · intro r n _; exact ite_eq_right n
  | succ k ih =>
    obtain ⟨y,path,c,next⟩ := ih (by omega)
    rw [ite_eq_right (by omega)] at path
    obtain ⟨z,step,after,index⟩ := iteration h c next (by omega)
    rw [show 3+5*(k+1) = 3+5*k+5 by omega]
    exact ⟨z,path.trans step,after,index⟩

def copyCost (n : Nat) := if n = 0 then 2 else 3+5*n

theorem copy (h : Paid i q x) :
    ∃ y, Trace 0x11e6cb x 0x11e6e8 y (copyCost q.code.length) ∧ Copied q x y q.code.length := by
  by_cases empty : q.code.length = 0
  · rw [empty]
    refine ⟨tested x,.step sites.test rfl (.step sites.skip ?_ .done),
      fun _ _ _ => rfl,fun _ _ => rfl,fun _ hj => by omega⟩
    change (if (tested x).zf = true then 0x11e6e8 else 0x11e6d0) = 0x11e6e8
    simp [test h,empty]
  · obtain ⟨y,path,c,_⟩ := prefix_run h empty _ (Nat.le_refl _)
    rw [ite_eq_left rfl] at path
    rw [copyCost,ite_eq_right empty]
    exact ⟨y,path,c⟩

#print axioms copy
end FormLang.Architecture.ServiceResidentStage
