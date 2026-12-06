/-! Whole-artifact runtime admission. The release authority selects the policy;
    a candidate supplies only a proof about the actual final bytes. `cycles` is
    a target model's *specified workload objective*, never an inferred hardware
    fact. Invalid binaries may have arbitrary costs: they are not competitors. -/
namespace FormLang.Runtime

abbrev Artifact := List UInt8

structure Policy where
  /-- Target legality, ABI, termination and behavior for every required input. -/
  correct : Artifact → Prop
  /-- A single comparable natural-valued cycle objective for this workload. -/
  cycles : Artifact → Nat

/-- No cost estimate, benchmark, or source-level `Fn` substitutes for this type. -/
structure Certificate (p : Policy) (artifact : Artifact) : Prop where
  correct : p.correct artifact
  fastest : ∀ other, p.correct other → p.cycles artifact ≤ p.cycles other

/-- A released program cannot be constructed from raw bytes alone. The type
also prevents moving a release to a different workload or target by accident. -/
structure Program (p : Policy) where
  bytes : Artifact
  certified : Certificate p bytes

/-- Sound admission and actual support for an entire task family are distinct:
coverage requires an inhabitant at *every* promised task, not an empty gate. -/
def Coverage {Task : Type} (spec : Task → Policy) : Prop := ∀ t, Nonempty (Program (spec t))

/-- Route from a separately justified cycle floor and matching upper bound. -/
theorem Certificate.ofBounds {p : Policy} {a : Artifact} {floor : Nat}
    (ok : p.correct a) (upper : p.cycles a ≤ floor)
    (lower : ∀ other, p.correct other → floor ≤ p.cycles other) : Certificate p a :=
  ⟨ok, fun other meets => Nat.le_trans upper (lower other meets)⟩

theorem rejectsSlower {p : Policy} {a b : Artifact} (hb : p.correct b)
    (faster : p.cycles b < p.cycles a) : ¬ Certificate p a :=
  fun ha => (Nat.not_lt_of_ge (ha.fastest b hb)) faster

/-- A model result is not a hardware result. This sufficient transfer rule
requires competitor coverage and preserved timing comparisons on the *same*
bytes. Calibration measurements alone are not these hypotheses. -/
theorem Certificate.transfer {model actual : Policy} {a : Artifact}
    (cert : Certificate model a) (valid : actual.correct a)
    (covered : ∀ b, actual.correct b → model.correct b)
    (ordered : ∀ b, actual.correct b → model.cycles a ≤ model.cycles b →
      actual.cycles a ≤ actual.cycles b) : Certificate actual a :=
  ⟨valid, fun b hb => ordered b hb (cert.fastest b (covered b hb))⟩

/-- Stronger per-input meaning. A workload-optimal certificate is NOT a
promise that the binary wins on every individual input. -/
def EveryInput {I : Type} (policy : I → Policy) (a : Artifact) : Prop :=
  ∀ i, Certificate (policy i) a

end FormLang.Runtime
