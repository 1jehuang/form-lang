import FormLang.Machine.ObjectAbi

namespace FormLang.Machine.RegEnd
open FormLang.Machine.Obj FormLang.Isa FormLang.Machine.Proc FormLang.Machine.StackBytes

variable {c : Call} {h : Homes} {s : State} {t : HW} {o : Result}

private theorem moved (ok : Valid h) (r : RegRel c h s t)
    (a : legal (.regs h) o = true) :
    let u := linear t (moves (.regs h) o)
    values s u o ∧ u.r 4 = t.r 4 ∧ u.mem = t.mem := by
  cases o with
  | void => exact ⟨trivial,rfl,rfl⟩
  | one i =>
    simp only [legal, Mode.has, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at a
    simp only [moves]
    split
    · exact ⟨r.homes i a.1,rfl,rfl⟩
    · rename_i hi
      have e := r.homes i a.1
      rw [a.2.resolve_left hi] at e
      exact ⟨e,rfl,rfl⟩
  | pair i j =>
    simp only [legal, Mode.has, Bool.and_eq_true, decide_eq_true_eq] at a
    have nz : h j ≠ 0 := by
      rw [ok.abi j a.2 a.1.1.2]
      unfold arg
      split <;> decide
    refine ⟨⟨r.homes i a.1.2, ?_⟩,rfl,rfl⟩
    change (if h j = 0 then t.r (h i) else t.r (h j)) = s.r j
    rw [ite_eq_right nz, r.homes j a.2]

private theorem advance {i : Nat} (p : t.r 4 = cell c.sp 6 i) :
    (t.pop (keep i)).r 4 = cell c.sp 6 (i+1) := by
  have ne : 4 ≠ keep i := by unfold keep; split <;> decide
  change (if 4 = keep i then _ else t.r 4 + 8) = _
  rw [ite_eq_right ne,p,cell,cell,UInt64.add_assoc,Nat.mul_succ 8 i,UInt64.ofNat_add]
  rfl

private theorem restore {u : HW} (r : RegRel c h s t) (v : values s u o)
    (p : u.r 4 = t.r 4) (m : u.mem = t.mem) :
    Returned c (.regs h) o s (linear u (saved.reverse.map Uop.pop)).ret := by
  have p0 : u.r 4 = cell c.sp 6 0 := by
    rw [p,r.sp,cell, Nat.mul_zero, show UInt64.ofNat 0 = 0 by rfl, UInt64.add_zero]
    rfl
  have p1 := advance p0
  have p2 := advance p1
  have p3 := advance p2
  have p4 := advance p3
  have p5 := advance p4
  have p6 := advance p5
  rw [top] at p6
  have read (i : Nat) (hi : i < 6) (b : Word) (e : b = cell c.sp 6 i) :
      readLE u.mem b 8 = c.caller.r (keep i) := by rw [e,m,r.saves i hi]
  refine ⟨?_,congrArg (· + 8) p6,?_,?_,?_⟩
  · change readLE u.mem ((((((u.pop 15).pop 14).pop 13).pop 12).pop 5).pop 3 |>.r 4) 8 = _
    exact (congrArg (fun b => readLE u.mem b 8) p6).trans (by rw [m,r.ret])
  · intro i hi
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact read 5 (by decide) _ p5
    · exact read 4 (by decide) _ p4
    · exact read 3 (by decide) _ p3
    · exact read 2 (by decide) _ p2
    · exact read 1 (by decide) _ p1
    · exact read 0 (by decide) _ p0
  · cases o <;> exact v
  · change Data c 6 s.mem u.mem
    rw [m]
    exact r.data

theorem correct {c : Call} {h : Homes} {s : State} {t : HW} {o : Result}
    (ok : Valid h) (r : RegRel c h s t) (a : legal (.regs h) o = true) :
    Returned c (.regs h) o s (linear t (epilogue (.regs h) o)).ret := by
  obtain ⟨v,p,m⟩ := moved ok r a
  rw [epilogue,linear,List.foldl_append]
  exact restore r v p m

end FormLang.Machine.RegEnd
