import FormLang.Machine.ObjectAbi

namespace FormLang.Machine.SpillBody
open FormLang.Machine.Obj FormLang.Isa FormLang.Machine.Proc FormLang.Machine.StackBytes

variable {c : Call} {s : State} {t t' : HW}

private def Stable (t t' : HW) := ∀ j, j ≠ 0 → j ≠ 1 → t'.r j = t.r j

private theorem preserve (r : SpillRel c s t) (h : Stable t t') :
    ∀ j ∈ saved, t'.r j = c.caller.r j := by
  intro j hj
  rw [h, r.saves j hj] <;> intro e <;> subst j <;> simp [saved] at hj

private theorem slotWrite (r : SpillRel c s t) {d : Nat} {v : Word} (hd : d < 27)
    (h : Stable t t') (m : t'.mem = writeLE t.mem (cell c.sp 27 d) v 8) :
    SpillRel c (s.set d v) t' := by
  refine ⟨(h 4 (by decide) (by decide)).trans r.sp,
    (h 10 (by decide) (by decide)).trans r.base,
    (h 11 (by decide) (by decide)).trans r.index, ?_, preserve r h, ?_, ?_⟩
  · intro j hj
    rw [m, read_update _ _ _ (by decide) (Nat.le_of_lt hd) (Nat.le_of_lt hj), r.slots j hj]
    simp only [State.set, put, eq_comm]
  · rw [m]; exact r.data.slot hd v
  · rw [m, read_return _ _ _ (by decide) hd, r.ret]

private theorem guestWrite (r : SpillRel c s t) {p v : Word} {k : Nat} (a : Apart c 27 p k)
    (h : Stable t t') (m : t'.mem = writeLE t.mem p v k) :
    SpillRel c {s with mem := writeLE s.mem p v k} t' := by
  refine ⟨(h 4 (by decide) (by decide)).trans r.sp,
    (h 10 (by decide) (by decide)).trans r.base,
    (h 11 (by decide) (by decide)).trans r.index, ?_, preserve r h, ?_, ?_⟩
  · intro j hj
    rw [m, a.slot _ _ hj]; exact r.slots j hj
  · rw [m]; exact r.data.write p v k
  · rw [m, a.ret, r.ret]

theorem correct {c : Call} {s : State} {t : HW} {i : Instr}
    (r : SpillRel c s t) (u : usedBy .spill i = true) (a : safe c 27 s i) :
    SpillRel c (effect c.gp s i) (linear t (ops .spill i)) ∧ Flag s (linear t (ops .spill i)) i := by
  cases i with
  | jmp => exact ⟨r, trivial⟩
  | bz x _ =>
    have hx : x < 27 := of_decide_eq_true u
    refine ⟨⟨r.sp, r.base, r.index, r.slots, r.saves, r.data, r.ret⟩, ?_⟩
    change (readLE t.mem (t.r 11 + Obj.disp x) 8 == 0) = (s.r x == 0)
    rw [r.index, spill, r.slots x hx]
  | basic b =>
    refine ⟨?_, trivial⟩
    cases b <;> simp [usedBy, operands, Mode.has] at u
    case fence => exact r
    case' li => apply slotWrite r u
    case' add => apply slotWrite r u.1
    case' sub => apply slotWrite r u.1
    case' ld => apply slotWrite r u.1
    case' ldw => apply slotWrite r u.1
    case' st => apply guestWrite r a
    case' stw => apply guestWrite r a
    all_goals
      try intro j j0 j1
      simp (disch := first | assumption | exact u.1 | exact u.2 | exact u.2.1 | exact u.2.2)
        [r.slots, ops, spillOps, linear, getSlot, setSlot, exec, HW.minus, HW.set, put,
        r.index, spill, r.base, State.addr, *]
    case ld.m => rw [r.data.read (show Apart c 27 (_ + _ * 8) 8 from a)]
    case ldw.m => rw [r.data.read (show Apart c 27 (_ + _) _ from a)]
    all_goals split <;> simp [put, r.index, spill, *]

end FormLang.Machine.SpillBody
