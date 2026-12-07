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

/-- Fixed independently of the binary. A case comprises both an admissible input
and any initial machine conditions the timing guarantee quantifies over.
Correctness is global so a competitor cannot specialize to a single input. -/
structure Profile where
  Case : Type
  nonempty : Nonempty Case
  correct : Artifact → Prop
  cycles : Case → Artifact → Nat

def Profile.atCase (p : Profile) (i : p.Case) : Policy := ⟨p.correct, p.cycles i⟩

def Pointwise (p : Profile) (bytes : Artifact) : Prop := EveryInput p.atCase bytes

/-- A reviewed specification constrains possible implementations, rather than
assigning an assumed value to an undocumented parameter. -/
structure HardwareContract where
  World : Type
  allowed : World → Prop
  consistent : ∃ w, allowed w
  profile : World → Profile

def Guaranteed (c : HardwareContract) (bytes : Artifact) : Prop :=
  ∀ w, c.allowed w → Pointwise (c.profile w) bytes

/-- Restricting the possible worlds preserves every established guarantee. -/
theorem Guaranteed.restrict {c : HardwareContract} {a : Artifact} (h : Guaranteed c a)
    (extra : c.World → Prop) (consistent : ∃ w, c.allowed w ∧ extra w) :
    Guaranteed { c with allowed := fun w => c.allowed w ∧ extra w, consistent } a :=
  fun w hw => h w hw.1

structure Program (c : HardwareContract) where
  bytes : Artifact
  certified : Guaranteed c bytes

theorem Program.correct {c : HardwareContract} (a : Program c) (w : c.World)
    (hw : c.allowed w) : (c.profile w).correct a.bytes := by
  obtain ⟨i⟩ := (c.profile w).nonempty
  exact (a.certified w hw i).correct

theorem rejectsOnOneCase {p : Profile} {a b : Artifact} (i : p.Case)
    (hb : p.correct b) (h : p.cycles i b < p.cycles i a) : ¬ Pointwise p a :=
  fun cert => rejectsSlower (p := p.atCase i) hb h (cert i)

/-- Sound admission alone does not imply coverage of all promised tasks. -/
def Coverage {Task : Type} (spec : Task → HardwareContract) : Prop := ∀ t, Nonempty (Program (spec t))

end FormLang.Runtime
