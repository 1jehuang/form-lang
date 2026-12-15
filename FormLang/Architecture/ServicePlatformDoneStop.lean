import FormLang.Architecture.ServicePlatformDoneMonotone

/-! Accept the projected exit OUT before executing the fallthrough HLT. -/
namespace FormLang.Architecture.ServicePlatformDoneStop
open ServicePlatformDoneStep
open BootSerialReturn (S Uart)

def attempt (lsr : Nat → Nat) (n : Nat) (s : S) : Option S := do
  let t ← run lsr n s
  guard (t.pc = 0x10106a ∧ t.log.getLast? = some (.wr 0xf4 16))
  return t

private theorem run_append {lsr s u n} (p : Path lsr s u n) (k : Nat) :
    run lsr (n + k) s = run lsr k u := by
  induction p with
  | refl => rw [Nat.zero_add]
  | step h _ ih => rw [Nat.succ_add, run, h]; exact ih

theorem exact_run {lsr s u z n} (p : Path lsr s u n) (pc : u.pc = 0x10106a)
    (event : u.log.getLast? = some (.wr 0xf4 16))
    (before : ∀ i, i < n → ∀ v, Path lsr s v i → Uart v)
    (halt : ServicePlatformDoneStep.step lsr u = some z) (next : z.pc = 0x10106b)
    (i : Nat) : attempt lsr i s = if i = n then some u else none := by
  rcases Nat.lt_trichotomy i n with lt | rfl | gt
  · obtain ⟨v, pre, _⟩ := ServicePlatformDoneCuts.split p i (Nat.le_of_lt lt)
    have ne : v.log.getLast? ≠ some (.wr 0xf4 16) := by
      intro h
      have uart := before i lt v pre _ (List.mem_of_getLast? h)
      simp at uart
    simp [attempt, pre.exec, guard, ne, Nat.ne_of_lt lt] <;> rfl
  · simp [attempt, p.exec, guard, pc, event]
  · rw [ite_eq_right (Nat.ne_of_gt gt)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le gt
    unfold attempt
    rw [run_append (p.append (.one halt))]
    cases k with
    | zero => simp [run, guard, next] <;> rfl
    | succ =>
      have stop : step lsr z = none := by simp only [step, next]; rfl
      simp [run, stop]

#print axioms attempt
#print axioms exact_run
end FormLang.Architecture.ServicePlatformDoneStop
