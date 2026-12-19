import FormLang.Machine.ObjectAbi

namespace FormLang.Machine.SpillStart
open FormLang.Machine.Obj FormLang.Isa FormLang.Machine.Proc FormLang.Machine.StackBytes

private structure Frame (c : Call) (i : Nat) (t : HW) : Prop where
  sp : t.r 4 = cell c.sp 27 i
  zero : t.r 0 = 0
  regs : ∀ r, r ≠ 4 → r ≠ 0 → t.r r = c.caller.r r
  slots : ∀ j, i ≤ j → j < 27 → readLE t.mem (cell c.sp 27 j) 8 = (inputs .spill c).r j
  data : Data c 27 c.caller.mem t.mem
  ret : readLE t.mem c.sp 8 = c.address

private theorem push {c : Call} {i : Nat} {t : HW} (h : Frame c (i+1) t)
    (hi : i < 27) (r : Nat) (v : t.r r = (inputs .spill c).r i) :
    Frame c i (exec t (.push r)) := by
  have p : t.r 4 - 8 = cell c.sp 27 i := by
    rw [h.sp, cell, cell, Nat.mul_add, Nat.mul_one, UInt64.ofNat_add, ← UInt64.add_assoc]
    exact UInt64.add_sub_cancel _ _
  have m : (exec t (.push r)).mem = writeLE t.mem (cell c.sp 27 i) (t.r r) 8 := by
    change writeLE t.mem (t.r 4 - 8) _ 8 = _
    rw [p]
  refine ⟨p,h.zero,?_,?_,?_,?_⟩
  · intro a ha hb
    simpa only [exec,HW.push,HW.set,put,ite_eq_right ha] using h.regs a ha hb
  · intro j hj hj'
    rw [m, read_update _ _ _ (by decide) (Nat.le_of_lt hi) (Nat.le_of_lt hj')]
    split
    · subst j; exact v
    · exact h.slots j (by omega) hj'
  · rw [m]; exact h.data.slot hi _
  · rw [m, read_return _ _ _ (by decide) hi, h.ret]

private theorem zeros (c : Call) (n : Nat) (hn : n ≤ 21) :
    Frame c (27-n) (linear (exec c.caller (.zero 0)) (List.replicate n (.push 0))) := by
  induction n with
  | zero =>
    refine ⟨(top c.sp 27).symm,rfl,?_,?_,fun _ _ => rfl,rfl⟩
    · intro a _ ha
      change put c.caller.r 0 0 a = _
      exact ite_eq_right ha
    · intro j hj hj'; omega
  | succ n ih =>
    have h := ih (by omega)
    rw [show 27-n = 27-(n+1)+1 by omega] at h
    rw [List.replicate_succ', linear, List.foldl_append]
    apply push h (by omega) 0
    rw [h.zero]
    simp only [inputs, ite_eq_right (show ¬ 27-(n+1) < 6 by omega)]

private theorem finish {c : Call} {t : HW} (h : Frame c 0 t) :
    SpillRel c (inputs .spill c) (linear t [.offset 11 4 104,.imm 10 c.gp]) := by
  have sp : t.r 4 = c.sp - 216 := by
    rw [h.sp,cell,show UInt64.ofNat (8*0) = 0 by rfl, UInt64.add_zero]; rfl
  refine ⟨sp,rfl,congrArg (· + (104 : Word)) sp,fun i => h.slots i (Nat.zero_le i),?_,h.data,h.ret⟩
  intro i hi
  simp [saved] at hi
  have a : i ≠ 10 := by omega
  have b : i ≠ 11 := by omega
  simp only [linear,List.foldl_cons,List.foldl_nil,exec,HW.set,put,ite_eq_right a,ite_eq_right b]
  exact h.regs i (by omega) (by omega)

private theorem args {c : Call} {t : HW} (h6 : Frame c 6 t) :
    SpillRel c (inputs .spill c) (linear t [.push 9,.push 8,.push 1,.push 2,.push 6,.push 7,.offset 11 4 104,.imm 10 c.gp]) := by
  have h5 := push (i := 5) h6 (by decide) 9 (h6.regs 9 (by decide) (by decide))
  have h4 := push (i := 4) h5 (by decide) 8 (h5.regs 8 (by decide) (by decide))
  have h3 := push (i := 3) h4 (by decide) 1 (h4.regs 1 (by decide) (by decide))
  have h2 := push (i := 2) h3 (by decide) 2 (h3.regs 2 (by decide) (by decide))
  have h1 := push (i := 1) h2 (by decide) 6 (h2.regs 6 (by decide) (by decide))
  have h0 := push (i := 0) h1 (by decide) 7 (h1.regs 7 (by decide) (by decide))
  simp only [linear,List.foldl_cons,List.foldl_nil]
  exact finish h0

theorem correct (c : Call) : SpillRel c (inputs .spill c) (linear c.caller (prologue c .spill)) := by
  have h6 := zeros c 21 (by decide)
  rw [prologue,linear,List.foldl_append,List.foldl_append]
  exact args h6

end FormLang.Machine.SpillStart
