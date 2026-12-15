import FormLang.Architecture.ServicePlatformDoneStep

/-! Exact fuel for reaching the projected DONE window's exclusive endpoint. -/
namespace FormLang.Architecture.ServicePlatformDoneCuts
open BootSerialReturn (S)
open ServicePlatformDoneStep

variable {lsr : Nat → Nat} {s t : S} {n : Nat}

theorem split (p : Path lsr s t n) (i : Nat) (hi : i ≤ n) :
    ∃ u, Path lsr s u i ∧ Path lsr u t (n-i) := by
  induction i generalizing s n with
  | zero => exact ⟨s, .refl _, p⟩
  | succ i ih =>
    cases p with
    | refl => omega
    | step h tail =>
      obtain ⟨u, a, b⟩ := ih tail (Nat.le_of_succ_le_succ hi)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨u, .step h a, b⟩

theorem unique (p : Path lsr s t n) {u} (q : Path lsr s u n) : t = u :=
  Option.some.inj (p.exec.symm.trans q.exec)

def attempt (lsr : Nat → Nat) (n : Nat) (s : S) : Option S := do
  let t ← run lsr n s
  guard (t.pc = 0x10106b)
  return t

private theorem stopped (pc : s.pc = 0x10106b) : step lsr s = none := by
  simp only [step, pc]
  rfl

theorem exact_run (p : Path lsr s t n) (pc : t.pc = 0x10106b) (i : Nat) :
    attempt lsr i s = if i = n then some t else none := by
  induction p generalizing i with
  | refl =>
    cases i with
    | zero => simp [attempt, run, guard, pc]
    | succ => simp [attempt, run, stopped pc]
  | @step s _ _ _ h _ ih =>
    cases i with
    | zero =>
      have ne : s.pc ≠ 0x10106b := by
        intro e
        rw [stopped e] at h
        contradiction
      simp [attempt, run, guard, ne]
    | succ i => simpa [attempt, run, h] using ih pc i

#print axioms split
#print axioms unique
#print axioms attempt
#print axioms exact_run
end FormLang.Architecture.ServicePlatformDoneCuts
