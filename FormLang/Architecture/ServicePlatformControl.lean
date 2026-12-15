import FormLang.Architecture.BootSerialReturn

/-! Deterministic execution of a linked, zero-I/O instruction slice. The caller
    supplies the decoder window and the word-level transition on decoded ops. -/
namespace FormLang.Architecture.ServicePlatformControl
open BootSerialReturn (S)

inductive Path {Op : Type} (fetch : Nat → Option (Op × Nat)) (act : Op → Nat → S → S) : S → S → Nat → Prop where
  | refl (s) : Path fetch act s s 0
  | step {s t op len n} : fetch s.pc = some (op,len) → Path fetch act (act op len s) t n →
      Path fetch act s t (n+1)

variable {Op : Type} {fetch : Nat → Option (Op × Nat)} {act : Op → Nat → S → S} {s t u : S} {n k : Nat}

theorem Path.trans (p : Path fetch act s t n) (q : Path fetch act t u k) : Path fetch act s u (n+k) := by
  induction p with
  | refl => simpa using q
  | step f _ ih => rw [Nat.add_right_comm]; exact .step f (ih q)

def run (fetch : Nat → Option (Op × Nat)) (act : Op → Nat → S → S) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => do
    let (op,len) ← fetch s.pc
    run fetch act n (act op len s)

theorem replay : run fetch act n s = some t ↔ Path fetch act s t n := by
  induction n generalizing s with
  | zero =>
    constructor
    · intro h; cases Option.some.inj h; exact .refl _
    · intro h; cases h; rfl
  | succ n ih =>
    constructor
    · intro h
      rw [run] at h
      cases e : fetch s.pc with
      | none => rw [e] at h; contradiction
      | some p =>
        obtain ⟨op,len⟩ := p
        rw [e] at h
        exact .step e (ih.mp h)
    · intro h; cases h with
      | step f r => rw [run,f]; exact ih.mpr r

theorem split (p : Path fetch act s t n) (i : Nat) (hi : i ≤ n) :
    ∃ u, Path fetch act s u i ∧ Path fetch act u t (n-i) := by
  induction i generalizing s n with
  | zero => exact ⟨s, .refl _, p⟩
  | succ i ih =>
    cases p with
    | refl => omega
    | step h tail =>
      obtain ⟨u, a, b⟩ := ih tail (Nat.le_of_succ_le_succ hi)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨u, .step h a, b⟩

theorem unique (p : Path fetch act s t n) {u} (q : Path fetch act s u n) : t = u :=
  Option.some.inj ((replay.mpr p).symm.trans (replay.mpr q))

#print axioms Path.trans
#print axioms replay
#print axioms split
#print axioms unique
end FormLang.Architecture.ServicePlatformControl
