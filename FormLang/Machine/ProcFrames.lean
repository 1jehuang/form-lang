import FormLang.Machine.Lower

namespace FormLang.Machine.Proc

private theorem sweep_save (rs : List Reg) (i : Nat) (t : CPU) :
    sweep t (save i rs) = some {t with f := saveArgs t.r t.f i rs} := by
  induction rs generalizing i t with
  | nil => rfl
  | cons r rs ih => simp only [save, sweep, put_exec, Option.bind_some, ih, saveArgs]

theorem enter_correct (n k : Nat) : Implements (lower (.enter n k)) (.enter n k) := by
  intro fall t
  simp only [lower, Block.run, Stmt.eval]
  split <;> rename_i h
  · have hz := eq_of_beq h
    simp only [List.cons_append, List.nil_append, sweep, Ins.exec, Option.bind_some,
      sweep_save, hz, UInt64.sub_zero]
    constructor
    exact ⟨rfl, rfl, by simp⟩
  · simp only [List.cons_append, List.nil_append, sweep, Ins.exec, Option.bind_some, sweep_save]
    constructor
    exact ⟨rfl, rfl, by simp⟩

private theorem sweep_prepare (rs : List Reg) (vs : List Val) (t : CPU) (hd : rs.Nodup) :
    ∃ u, sweep t (prepare rs vs) = some u ∧ u.f = t.f ∧
      (∀ r v, (r,v) ∈ rs.zip (vs.map (Val.get t.f)) → u.r r = v) ∧
      ∀ r, r ∉ rs → u.r r = t.r r := by
  induction rs generalizing vs t with
  | nil => exact ⟨t, rfl, rfl, by simp, by simp⟩
  | cons r rs ih =>
    cases vs with
    | nil => exact ⟨t, rfl, rfl, by simp, by simp⟩
    | cons v vs =>
      obtain ⟨hn, ht⟩ := List.nodup_cons.mp hd
      obtain ⟨u, hu, hf, hv, hp⟩ := ih vs (t.set r (v.get t.f)) ht
      refine ⟨u, ?_, hf, ?_, ?_⟩
      · simp only [prepare, sweep, operand_exec, Option.bind_some, hu]
      · intro a w hw
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hw
        rcases hw with ⟨rfl, rfl⟩ | hw
        · rw [hp _ hn]; simp [CPU.set]
        · exact hv a w hw
      · intro a ha
        simp only [List.mem_cons, not_or] at ha
        rw [hp _ ha.2]
        simp [CPU.set, ha.1]

theorem call_correct (q : Nat) (vs : List Val) : Implements (lower (.call q vs)) (.call q vs) := by
  intro fall t
  obtain ⟨u, hu, hf, hv, _⟩ := sweep_prepare args vs t (by decide)
  simp only [lower, Block.run, hu, Stmt.eval]
  constructor
  exact ⟨rfl, congrArg (fun f : Frame => f.push (UInt64.ofNat fall)) hf, hv⟩

theorem capture_correct (i : Nat) : Implements (lower (.capture i)) (.capture i) := by
  intro fall t
  simp only [lower, Block.run, sweep, put_exec, Option.bind_some, Stmt.eval]
  constructor
  exact ⟨rfl, rfl, by simp⟩

theorem leave_correct (x : Val) : Implements (lower (.leave x)) (.leave x) := by
  intro fall t
  simp only [lower, Block.run, sweep, operand_exec, Option.bind_some, Stmt.eval]
  constructor
  refine ⟨rfl, rfl, ?_⟩
  intro r v h
  simp only [List.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

end FormLang.Machine.Proc
