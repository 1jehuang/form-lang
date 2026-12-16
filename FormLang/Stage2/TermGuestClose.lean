import FormLang.Stage2.TermGuestOperands

/-!
# Closing a binder on the actual operand and context stacks

`leave` reads the old floor and domain before any stores. A Pi needs a
sort and the maximum of the two levels unless the body is propositional.
A lambda instead requests the domain/body-type pair after its first call.
-/
namespace FormLang.Stage2.TermGuest
open TermMemo TermHeap

private def level (v u : Nat) := if v = 0 then v else if v ≥ u then v else u

private def leave (s : St) : St :=
  let ctx := s.regs R.ctx-3
  let sp := s.regs R.sp-2
  let s := setReg (setReg (setReg s R.ctx ctx) R.floor (s.mem ctx)) R.sp sp
  setReg (setReg s R.a (s.mem (ctx+1))) R.b (s.mem sp)

private theorem select (s : St) (v : Nat) :
    Run (B.closeBinder.drop 11) (setReg s R.arg v) B.pi
      (setReg s R.arg (level v (s.mem (s.regs R.ctx+2)))) := by
  unfold level
  split
  · rename_i zero; exact .yes (decide_eq_true zero) .refl
  rename_i nz
  refine .no (decide_eq_false nz) ?_
  split
  · rename_i high; exact .yes (decide_eq_true high) .refl
  rename_i low
  refine .no (decide_eq_false low) (.assign (.label ?_))
  have overwrite (u) : setReg (setReg s R.arg v) R.arg u = setReg s R.arg u := by
    refine NamedScalar.State.ext ?_ rfl
    funext i; by_cases eq : i = R.arg <;> simp [setReg,eq]
  change Run B.pi (setReg (setReg s R.arg v) R.arg (s.mem (s.regs R.ctx+2))) _ _
  rw [overwrite]; exact .refl

variable {s : St} {w : World} {σ : TermKernel.State} {d : Nat}

private theorem close_inputs (layout : Layout w σ d) (frame : context σ.binders ≠ 50000)
    (only : σ.sp = σ.floor+2) :
    let p := σ.sp-2
    let q := context σ.binders-3
    Ptr w.len (w.mem (q+1)) ∧ Ptr w.len (w.mem p) ∧ Ptr w.len (w.mem (p+1)) ∧
      (w.mem (w.mem (p+1)) = 0 → level (levelAt w.mem p) (w.mem (q+2)) < 2^64) := by
  obtain ⟨ds,_|⟨b,bs⟩,es⟩ := σ
  · exact (frame rfl).elim
  have len : es.length = 1 := by simp only [TermKernel.State.sp] at only; omega
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp len
  rw [only,Nat.add_sub_cancel,context_cons,Nat.add_sub_cancel]
  have ctx := layout.frames.1
  have top := layout.stack.1
  refine ⟨ctx.domain.ptr,top.term.ptr,top.type.ptr,?_⟩
  intro sort
  have body := top.type
  rw [body.asSort sort] at body
  have vb : levelAt w.mem (floorOf (b::bs)) < 2^64 := body.level layout.ready.heap
  have ub : w.mem (context bs+2) < 2^64 := ctx.sort.symm ▸ ctx.fits
  change level (levelAt w.mem (floorOf (b::bs))) (w.mem (context bs+2)) < 2^64
  unfold level
  split
  · exact vb
  · split <;> assumption

private theorem function_valid {p q : Nat} (lo : 100000 ≤ p) (hi : p ≤ 524282)
    (low : 9902 ≤ q+1 ∧ q+1 < 75000) (domain : Ptr w.len (w.mem (q+1)))
    (type : Ptr w.len (w.mem (p+1))) : Follow.Valid (.function q) w p := by
  intro v old same lift word
  change Admissible v.len (.intern ⟨2,v.mem (q+1),v.mem (p+1)⟩)
  rw [same (q+1) (.inl low) (by omega),same (p+1) (.inr (by omega)) (by omega)]
  exact ⟨by simp,domain.mono old.grow,type.mono old.grow⟩

theorem Active.close_run (h : Active s w σ d) (calls : CallCut)
    (cmd : s.regs R.op = 4 ∨ s.regs R.op = 5) (arg : s.regs R.arg = 0) : Worked B.closeBinder s w := by
  by_cases empty : s.regs R.ctx = 50000
  · exact .inl ⟨s,.yes (decide_eq_true empty) .refl,rfl⟩
  by_cases extra : s.regs R.sp ≠ s.regs R.floor+2
  · exact .inl ⟨s,.no (decide_eq_false empty) (.yes (decide_eq_true extra) .refl),rfl⟩
  let p := s.regs R.sp-2
  let q := s.regs R.ctx-3
  let tr (tag : Nat) : Triple := ⟨tag,w.mem (q+1),w.mem p⟩
  have len : p+2 = s.regs R.sp := by unfold p; omega
  have pos : p = (bank s).floor := by change p = s.regs R.floor; unfold p; omega
  have guard : σ.sp = σ.floor+2 := by rw [← h.sp,← h.floor]; omega
  have frame : context σ.binders ≠ 50000 := by rw [← h.ctx]; exact empty
  have first : Run B.closeBinder s (B.closeBinder.drop 7) (leave s) :=
    .no (decide_eq_false empty) (.no (decide_eq_false extra)
      (.assign (.assign (.assign (.assign (.assign .refl))))))
  have inputs := close_inputs h.layout frame guard
  rw [← h.sp,← h.ctx] at inputs
  obtain ⟨domain,body,type,levels⟩ := inputs
  have lo : 100000 ≤ p := by have := h.base; unfold p; omega
  have hi : p ≤ 524282 := by have := h.hi; unfold p; omega
  have regsEq : (bank (leave s)).push = (bank s).exit w.mem := by
    change Regs.mk (s.regs R.globals) q (s.mem q) (p+2) = _
    rw [h.mem,len]; rfl
  have jobEq (tag) : closeJob w.mem (bank s) tag = .intern (tr tag) := by
    unfold closeJob; rw [← pos]; rfl
  by_cases isLam : s.regs R.op = 5
  · let t := setReg (leave s) R.tag 3
    have setup : Prepared B.closeBinder s t (tr 3) (.function q) := by
      refine ⟨?_,⟨rfl,congrFun h.mem _,congrFun h.mem _⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact first.trans (.yes (decide_eq_true isLam) (.assign (.store (.assign (.jump .refl)))))
    have low : 9902 ≤ q+1 ∧ q+1 < 75000 := by
      have := h.layout.depth
      unfold q; rw [h.ctx]; unfold context; omega
    refine h.pushed calls setup lo hi (by omega) ⟨by simp [tr],domain,body⟩
      (function_valid lo hi low domain type) ?_
    intro u c lift _ push
    have eq : (bank t).push = (bank s).exit w.mem := regsEq
    rw [eq,isLam,arg]
    apply Action.lam empty (show s.regs R.sp = s.regs R.floor+2 by omega)
    rw [← pos,jobEq]; exact push
  let ty := s.mem (p+1)
  let a := setReg (leave s) R.p ty
  by_cases bad : s.mem ty ≠ 0
  · exact .inl ⟨a,first.trans (.no (decide_eq_false isLam) (.assign
      (.yes (decide_eq_true bad) .refl))),rfl⟩
  have sort : w.mem (w.mem (p+1)) = 0 := by rw [← h.mem]; change s.mem ty = 0; omega
  let v := levelAt s.mem p
  let u := s.mem (q+2)
  let t := setReg (setReg a R.arg (level v u)) R.tag 2
  have setup : Prepared B.closeBinder s t (tr 2) (.sort (level v u)) := by
    refine ⟨?_,⟨rfl,congrFun h.mem _,congrFun h.mem _⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have start : Run B.closeBinder s (B.closeBinder.drop 11) (setReg a R.arg v) :=
      first.trans (.no (decide_eq_false isLam) (.assign (.no (decide_eq_false bad) (.assign .refl))))
    exact start.trans ((select a v).trans (.assign (.store (.assign (.jump .refl)))))
  have word : level v u < 2^64 := by unfold v u; rw [h.mem]; exact levels sort
  refine h.pushed calls setup lo hi (by omega) ⟨by simp [tr],domain,body⟩ ?_ ?_
  · intro y old same lift small
    exact ⟨by simp,rfl,word,by simp⟩
  · intro y c lift _ push
    have eq : (bank t).push = (bank s).exit w.mem := regsEq
    rw [eq,show s.regs R.op = 4 by omega,arg]
    apply Action.pi empty (show s.regs R.sp = s.regs R.floor+2 by omega)
    · rw [← pos]; exact sort
    · have contEq : piCont w.mem (bank s) = sortCont (level v u) := by
        unfold piCont v u; rw [← pos,h.mem]; rfl
      rw [← pos,jobEq,contEq]; exact push

end FormLang.Stage2.TermGuest
