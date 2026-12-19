import FormLang.Machine.StackZone
namespace FormLang.Machine.ZoneBlock
open Proc StackZone

private theorem saves {t : CPU} (h : In t.f) (i : Nat) (rs : List Reg) :
    Along t (save i rs) := by
  induction rs generalizing t i with
  | nil => exact h
  | cons r rs ih =>
    refine ⟨h, fun u e => ?_⟩
    rw [put_exec] at e
    cases e
    apply ih; exact h

private theorem down (x y : UInt64) (h : y.toNat ≤ x.toNat) :
    (x-y).toNat = x.toNat - y.toNat := by
  exact UInt64.toNat_sub_of_le x y (show y ≤ x from h)

private theorem enter_ok {t : CPU} (n k : Nat) (h : In t.f)
    (r : Room t.f (.enter n k)) : Along t (lower (.enter n k)).body := by
  unfold Room at r
  have eight : (8 : UInt64).toNat = 8 := rfl
  have p := down t.f.sp 8 (by change 8 ≤ _; omega)
  have q := down (t.f.sp - 8) (frameSize k) (by rw [p]; change _ ≤ _ - 8; omega)
  have a : In (t.f.push t.f.bp) := by
    unfold In at *
    change 0x16cf50 ≤ (t.f.sp - 8).toNat + 3144 ∧ (t.f.sp - 8).toNat ≤ 0x16d000
    rw [p]; omega
  simp only [lower, List.cons_append, List.nil_append]
  refine ⟨h, fun u e => ?_⟩
  simp only [Ins.exec, Option.some.injEq] at e
  subst u
  refine ⟨a, fun v e => ?_⟩
  simp only [Ins.exec, Option.some.injEq] at e
  subst v
  split
  · exact saves a _ _
  · refine ⟨a, fun w e => ?_⟩
    simp only [Ins.exec, Option.some.injEq] at e
    subst w
    apply saves
    unfold In at *
    change 0x16cf50 ≤ (t.f.sp - 8 - frameSize k).toNat + 3144 ∧
      (t.f.sp - 8 - frameSize k).toNat ≤ 0x16d000
    rw [q,p]; omega

private theorem leave_ok {t : CPU} (x : Val) (h : In t.f)
    (r : Room t.f (.leave x)) : Along t (lower (.leave x)).body := by
  refine ⟨h, fun u e => ?_⟩
  rw [operand_exec] at e
  cases e
  refine ⟨h, fun v e => ?_⟩
  simp only [Ins.exec, Option.some.injEq] at e
  subst v
  unfold Room at r
  unfold In at h
  have eight : (8 : UInt64).toNat = 8 := rfl
  change 0x16cf50 ≤ (t.f.bp + 8).toNat + 3144 ∧ (t.f.bp + 8).toNat ≤ 0x16d000
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by change _ + 8 < 18446744073709551616; omega)]
  omega

private def flat : Ins → Prop
  | .pushBP | .alloc _ | .leave => False
  | _ => True

private theorem flat_step {i : Ins} {t u : CPU} (h : flat i) (e : i.exec t = some u) :
    u.f.sp = t.f.sp := by
  cases i
  case pushBP => exact False.elim h
  case alloc => exact False.elim h
  case leave => exact False.elim h
  case div => simp only [Ins.exec] at e; split at e <;> cases e <;> rfl
  case cmovB => simp only [Ins.exec] at e; split at e <;> cases e <;> rfl
  all_goals simp only [Ins.exec, Option.some.injEq] at e; subst u; rfl

private theorem flat_list {t : CPU} {xs : List Ins} (h : In t.f)
    (ok : ∀ i ∈ xs, flat i) : Along t xs := by
  induction xs generalizing t with
  | nil => exact h
  | cons i xs ih =>
    refine ⟨h, fun u e => ih (t := u) ?_ (fun j hj => ok j (List.mem_cons_of_mem _ hj))⟩
    unfold In
    rw [flat_step (ok i (by simp)) e]
    exact h

private theorem flat_operand (r : Reg) (x : Val) : flat (operand r x) := by
  cases x <;> exact True.intro

private theorem flat_prepare (rs : List Reg) (vs : List Val) :
    ∀ i ∈ prepare rs vs, flat i := by
  induction rs generalizing vs with
  | nil => simp [prepare]
  | cons r rs ih =>
    cases vs with
    | nil => simp [prepare]
    | cons x xs =>
      intro i hi
      rw [prepare, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact flat_operand _ _
      · exact ih xs i hi

private theorem flat_nil : ∀ i ∈ ([] : List Ins), flat i := by simp

private theorem flat_code (op : Op) : ∀ i ∈ op.code, flat i := by
  cases op <;> simp only [Op.code, List.forall_mem_cons] <;> (repeat constructor) <;> exact flat_nil

theorem lower_ok {t : CPU} {s : Stmt} (valid : In t.f) (room : Room t.f s) :
    Along t (lower s).body := by
  cases s with
  | enter n k => exact enter_ok n k valid room
  | leave x => exact leave_ok x valid room
  | call q vs => exact flat_list valid (flat_prepare args vs)
  | binary i op x y =>
    apply flat_list valid
    simp only [lower, List.forall_mem_append, List.forall_mem_cons, flat_operand]
    exact ⟨⟨⟨True.intro, True.intro, flat_nil⟩, flat_code op⟩, True.intro, flat_nil⟩
  | _ =>
    apply flat_list valid
    simp only [lower, List.forall_mem_cons, flat_operand] <;> (repeat constructor) <;> exact flat_nil

end FormLang.Machine.ZoneBlock
