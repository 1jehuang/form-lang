import FormLang.Machine.ObjectAbi

namespace FormLang.Machine.SpillEnd
open FormLang.Machine.Obj FormLang.Isa FormLang.Machine.Proc FormLang.Machine.StackBytes

private theorem restore (sp : Word) : sp - 216 + 104 + 112 = sp := by
  rw [UInt64.add_assoc]
  exact UInt64.sub_add_cancel sp 216

theorem correct {c : Call} {s : State} {t : HW} {o : Result} (r : SpillRel c s t)
    (a : legal .spill o = true) : Returned c .spill o s (linear t (epilogue .spill o)).ret := by
  have slot (i : Nat) (hi : i < 27) : readLE t.mem (t.r 11 + Obj.disp i) 8 = s.r i := by
    rw [r.index, StackBytes.spill, r.slots i hi]
  have idx : t.r 11 + 112 = c.sp := by rw [r.index, restore]
  cases o <;> constructor
  all_goals try exact r.data
  all_goals try exact True.intro
  all_goals try
    intro i hi
    have h := r.saves i hi
    simp [saved] at hi
    have hn : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 := by omega
    simpa [epilogue, moves, getSlot, linear, exec, HW.ret, HW.set, put,
      hn.1, hn.2.1, hn.2.2, Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2] using h
  all_goals simp [epilogue, moves, getSlot, linear, exec, HW.ret, HW.set, put, idx, r.ret, values]
  all_goals simp [legal, Mode.has] at a
  · apply slot; omega
  · constructor <;> apply slot <;> omega

end FormLang.Machine.SpillEnd
