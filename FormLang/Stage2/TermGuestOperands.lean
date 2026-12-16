import FormLang.Stage2.TermGuestPush

/-!
# Universe, local and application operands

The type job of a local uses the actual low slot. The application guards
compare *addresses*, and its second job is justified by the function type
and argument that must survive the first computation and first store.
-/
namespace FormLang.Stage2.TermGuest
open TermHeap TermMemo

namespace Active
variable {s : St} {w : World} {σ : TermKernel.State} {d : Nat}
variable (h : Active s w σ d)
include h

theorem lo : 100000 ≤ s.regs R.sp := by rw [h.sp]; exact sp_min _
theorem hi : s.regs R.sp ≤ 524282 := by rw [h.sp]; exact h.cap
theorem base : 100000 ≤ s.regs R.floor := by rw [h.floor]; exact floor_min _

theorem universe_run (calls : CallCut) (op : s.regs R.op = 0) : Worked B.univ s w := by
  let u := s.regs R.arg
  by_cases large : u > 31
  · exact .inl ⟨s,.yes (decide_eq_true large) .refl,rfl⟩
  let t := setReg (setReg (setReg (setReg s R.tag 0) R.a u) R.b 0) R.arg (u+1)
  have setup : Prepared B.univ s t ⟨0,u,0⟩ (.sort (u+1)) := by
    refine ⟨?_,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact .no (decide_eq_false large)
      (.assign (.assign (.assign (.assign (.store (.assign (.jump .refl)))))))
  refine h.pushed calls setup h.lo h.hi (by omega) ?_ ?_ ?_
  · simp [Admissible]; omega
  · intro v old same lift small
    simp [Follow.job,Admissible]; omega
  · intro u' c lift _ push
    rw [op]; exact .sort (Nat.le_of_not_lt large) push

private theorem local_type {i : Nat} (pos : i ≠ 0) (small : i ≤ 8192)
    (inside : 50000 ≤ localSlot (s.regs R.ctx) i) :
    Follow.Valid (.localVar (s.regs R.ctx) i) w (s.regs R.sp) := by
  rw [h.ctx] at inside ⊢
  cases i with
  | zero => contradiction
  | succ i =>
    have lt : i < σ.binders.length := by unfold localSlot context at inside; omega
    obtain ⟨_,_,dom⟩ := h.layout.frames.localAt lt
    let p := localSlot (context σ.binders) (i+1)+1
    have low : 9902 ≤ p ∧ p < 75000 := by
      have := h.layout.depth
      unfold p localSlot context; unfold localSlot context at inside; omega
    intro v old same lift word
    change Key.Valid ⟨v.mem p,0,0,i+1⟩ v.len
    rw [same p (.inl low) (by have := h.lo; omega)]
    exact ⟨dom.ptr.mono old.grow,.inl rfl,by simp,by dsimp only; omega⟩

theorem local_run (calls : CallCut) (op : s.regs R.op = 1) : Worked B.localVar s w := by
  let i := s.regs R.arg
  by_cases nz : i = 0
  · exact .inl ⟨s,.yes (decide_eq_true nz) .refl,rfl⟩
  by_cases big : i > 8192
  · exact .inl ⟨s,.no (decide_eq_false nz) (.yes (decide_eq_true big) .refl),rfl⟩
  let p := localSlot (s.regs R.ctx) i
  let a := setReg s R.p p
  by_cases low : p < 50000
  · exact .inl ⟨a,.no (decide_eq_false nz) (.no (decide_eq_false big)
      (.assign (.yes (decide_eq_true low) .refl))),rfl⟩
  let t := setReg (setReg (setReg a R.tag 1) R.a i) R.b 0
  have setup : Prepared B.localVar s t ⟨1,i,0⟩ (.localVar (s.regs R.ctx) i) := by
    refine ⟨?_,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact .no (decide_eq_false nz) (.no (decide_eq_false big) (.assign (.no (decide_eq_false low)
      (.assign (.assign (.assign (.store (.assign (.jump .refl)))))))))
  have small := Nat.le_of_not_lt big
  have inside := Nat.le_of_not_lt low
  refine h.pushed calls setup h.lo h.hi (by omega) ?_ (h.local_type nz small inside) ?_
  · simp [Admissible]; omega
  · intro u c lift _ push
    rw [op]; exact .localVar nz small inside push

private theorem app_requests (guard : s.regs R.floor+4 ≤ s.regs R.sp)
    (pi : s.mem (s.mem (s.regs R.sp-4+1)) = 2) :
    let p := s.regs R.sp-4
    Admissible w.len (.intern ⟨4,w.mem p,w.mem (p+2)⟩) ∧ Follow.Valid .app w p := by
  have lo := h.base
  have hi := h.hi
  rw [h.floor] at lo; rw [h.sp] at hi
  rw [h.sp,h.floor] at guard
  rw [h.mem,h.sp] at pi
  rw [h.sp]
  obtain ⟨ds,bs,_|⟨x,_|⟨f,es⟩⟩⟩ := σ
  · simp [TermKernel.State.sp] at guard; omega
  · simp [TermKernel.State.sp] at guard
  let p := (TermKernel.State.mk ds bs (x::f::es)).sp-4
  have bottom : 100000 ≤ p := by unfold p; omega
  have top : p ≤ 524282 := by unfold p; omega
  have loc : p = above (floorOf bs) es := by
    unfold p; change above (floorOf bs) (x::f::es)-4 = _
    rw [above_cons,above_cons]; omega
  have fn : Cells w p f := by rw [loc]; exact h.layout.stack.2.1
  have val : Cells w (p+2) x := by rw [loc,← above_cons (e := f)]; exact h.layout.stack.1
  obtain ⟨_,_,_,_,cod⟩ := fn.type.asPi pi
  refine ⟨⟨Nat.le_refl 4,fn.term.ptr,val.term.ptr⟩,?_⟩
  intro v old same lift word
  change Key.Valid ⟨v.mem (v.mem (p+1)+2),v.mem (p+2),0,lift⟩ v.len
  rw [same (p+1) (.inr (by omega)) (by omega),old.same _ fn.type.ptr 2 (by decide),
    same (p+2) (.inr (by omega)) (by omega)]
  exact ⟨cod.ptr.mono old.grow,.inr (val.term.ptr.mono old.grow),by simp,word⟩

theorem app_run (calls : CallCut) (op : s.regs R.op = 6) (arg : s.regs R.arg = 0) :
    Worked B.app s w := by
  by_cases short : s.regs R.sp < s.regs R.floor+4
  · exact .inl ⟨s,.yes (decide_eq_true short) .refl,rfl⟩
  let p := s.regs R.sp-4
  let ty := s.mem (p+1)
  let cut := setReg (setReg s R.sp p) R.p ty
  by_cases bad : s.mem ty ≠ 2
  · exact .inl ⟨cut,.no (decide_eq_false short) (.assign (.assign
      (.yes (decide_eq_true bad) .refl))),rfl⟩
  by_cases mismatch : s.mem (ty+1) ≠ s.mem (p+3)
  · exact .inl ⟨cut,.no (decide_eq_false short) (.assign (.assign
      (.no (decide_eq_false bad) (.yes (decide_eq_true mismatch) .refl)))),rfl⟩
  let t := setReg (setReg (setReg cut R.tag 4) R.a (s.mem p)) R.b (s.mem (p+2))
  have setup : Prepared B.app s t ⟨4,w.mem p,w.mem (p+2)⟩ .app := by
    refine ⟨?_,⟨rfl,congrFun h.mem _,congrFun h.mem _⟩,trivial,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact .no (decide_eq_false short) (.assign (.assign (.no (decide_eq_false bad)
      (.no (decide_eq_false mismatch) (.assign (.assign (.assign
        (.store (.assign (.jump .refl))))))))))
  have pi : s.mem ty = 2 := by omega
  have guard := Nat.le_of_not_lt short
  obtain ⟨ok,valid⟩ := h.app_requests guard pi
  have lo : 100000 ≤ p := by have := h.base; unfold p; omega
  have hi : p ≤ 524282 := by have := h.hi; unfold p; omega
  refine h.pushed calls setup lo hi (by omega) ok valid ?_
  intro u c lift small push
  have eq : (bank t).push = (bank s).applied := by
    have len : p+2 = s.regs R.sp-2 := by unfold p; omega
    exact congrArg (Regs.mk (s.regs R.globals) (s.regs R.ctx) (s.regs R.floor)) len
  rw [op,arg,eq]
  refine .app guard rfl ?_ ?_ small push
  · rw [← h.mem]; exact pi
  · rw [← h.mem]; change s.mem (ty+1) = s.mem (p+3); omega

end Active
end FormLang.Stage2.TermGuest
