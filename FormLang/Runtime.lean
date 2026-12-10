import FormLang.RuntimeMemory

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

/-- Release-visible semantics of one world. Equality compares predicates and
cost functions for ALL bytes and cases, not samples or the candidate alone. -/
structure WorldView (Metric : Type) where
  profile : Profile
  behaves : profile.Case → Artifact → Prop
  cost : profile.Case → Artifact → Metric → Nat
  body : profile.Case → Artifact → Metric → Nat
  glue : profile.Case → Artifact → Metric → Nat
  boundaryOK : profile.Case → Artifact → Prop
  addressLimit : Nat
  attempted : profile.Case → Artifact → Memory.Attempt → Prop

/-- Policy fixed by review, not by the proof author. `cost` measures the whole
artifact. `body` and `glue` must account for that cost without dropping a
crossing; `boundaryOK` names the independent semantic boundary obligation. -/
structure ReleaseContract extends HardwareContract where
  Metric : Type
  metricsNonempty : Nonempty Metric
  behaves : (w : World) → (profile w).Case → Artifact → Prop
  cost : (w : World) → (profile w).Case → Artifact → Metric → Nat
  body : (w : World) → (profile w).Case → Artifact → Metric → Nat
  glue : (w : World) → (profile w).Case → Artifact → Metric → Nat
  boundaryOK : (w : World) → (profile w).Case → Artifact → Prop
  /-- End-exclusive address limit and all attempted accesses at every reachable
  prefix, including failed accesses, across the whole artifact and its boundary. -/
  addressLimit : World → Nat
  attempted : (w : World) → (profile w).Case → Artifact → Memory.Attempt → Prop
  runtimeMinimum : Bool

  /-- Independently reviewed reference relation. Unspecified quantities admit
  all permitted values; the model must neither drop nor invent observable worlds. -/
  reference : WorldView Metric → Prop

def ReleaseContract.view (c : ReleaseContract) (w : c.World) : WorldView c.Metric :=
  ⟨c.profile w, c.behaves w, c.cost w, c.body w, c.glue w, c.boundaryOK w, c.addressLimit w, c.attempted w⟩

def ReleaseContract.Exact (c : ReleaseContract) : Prop :=
  ∀ v, c.reference v ↔ ∃ w, c.allowed w ∧ c.view w = v

def ReleaseContract.MemorySafe (c : ReleaseContract) (w : c.World) (a : Artifact) : Prop :=
  ∀ i e, c.attempted w i a e → Memory.Valid (c.addressLimit w) e

/-- Competitors must implement the whole task, not just the compared case. -/
def ReleaseContract.Correct (c : ReleaseContract) (w : c.World) (a : Artifact) : Prop :=
  (c.profile w).correct a ∧ (∀ i, c.behaves w i a) ∧ c.MemorySafe w a

/-- Task behavior alone (termination and specified behavior), without the
memory-safety requirement. -/
def ReleaseContract.Functional (c : ReleaseContract) (w : c.World) (a : Artifact) : Prop :=
  (c.profile w).correct a ∧ ∀ i, c.behaves w i a

/-- **Safety is zero cost.** Every functionally correct artifact, safe or not,
has a memory-safe correct artifact that is no worse on every case, every
declared metric and modeled cycles. Then requiring safety never excludes a
better program, so optimality among safe artifacts is optimality among all
functionally correct ones (`Released.paretoFunctional`). -/
def ReleaseContract.SafetyZeroCost (c : ReleaseContract) (w : c.World) : Prop :=
  ∀ b, c.Functional w b → ∃ b', c.Correct w b' ∧
    (∀ i m, c.cost w i b' m ≤ c.cost w i b m) ∧
    (∀ i, (c.profile w).cycles i b' ≤ (c.profile w).cycles i b)

structure Released (c : ReleaseContract) (a : Artifact) : Prop where
  hardwareExact : c.Exact
  correct : ∀ w, c.allowed w → c.Correct w a
  pareto : ∀ w, c.allowed w → ∀ i b, c.Correct w b →
    (∀ m, c.cost w i b m ≤ c.cost w i a m) → ∀ m, ¬ c.cost w i b m < c.cost w i a m
  boundary : ∀ w, c.allowed w → ∀ i, c.boundaryOK w i a
  accounted : ∀ w, c.allowed w → ∀ i m, c.cost w i a m = c.body w i a m + c.glue w i a m
  runtime : c.runtimeMinimum = true → ∀ w, c.allowed w → ∀ i b, c.Correct w b →
    (c.profile w).cycles i a ≤ (c.profile w).cycles i b
  /-- Release gate: the safety requirement costs nothing in every permitted world. -/
  safetyFree : ∀ w, c.allowed w → c.SafetyZeroCost w

/-- No functionally correct competitor, even a memory-unsafe one, dominates a
released artifact. -/
theorem Released.paretoFunctional {c : ReleaseContract} {a : Artifact} (h : Released c a)
    {w : c.World} (hw : c.allowed w) (i : (c.profile w).Case) {b : Artifact}
    (hb : c.Functional w b) (weak : ∀ m, c.cost w i b m ≤ c.cost w i a m) :
    ∀ m, ¬ c.cost w i b m < c.cost w i a m := by
  obtain ⟨b', hb', hle, _⟩ := h.safetyFree w hw b hb
  intro m hm
  exact h.pareto w hw i b' hb' (fun m => Nat.le_trans (hle i m) (weak m)) m
    (Nat.lt_of_le_of_lt (hle i m) hm)

/-- With a runtime-minimum contract, no functionally correct competitor, even a
memory-unsafe one, takes fewer modeled cycles. -/
theorem Released.runtimeFunctional {c : ReleaseContract} {a : Artifact} (h : Released c a)
    (hr : c.runtimeMinimum = true) {w : c.World} (hw : c.allowed w)
    (i : (c.profile w).Case) {b : Artifact} (hb : c.Functional w b) :
    (c.profile w).cycles i a ≤ (c.profile w).cycles i b := by
  obtain ⟨b', hb', _, hcy⟩ := h.safetyFree w hw b hb
  exact Nat.le_trans (h.runtime hr w hw i b' hb') (hcy i)

/-- If a functionally correct artifact beats every safe one, release is denied:
the contract's safety requirement would cost performance. -/
theorem rejectsCostlySafety {c : ReleaseContract} {a : Artifact} {w : c.World}
    (hw : c.allowed w) {b : Artifact} (hb : c.Functional w b) (i : (c.profile w).Case)
    (m : c.Metric) (better : ∀ b', c.Correct w b' → c.cost w i b m < c.cost w i b' m) :
    ¬ Released c a := fun h => by
  obtain ⟨b', hb', hle, _⟩ := h.safetyFree w hw b hb
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (hle i m) (better b' hb'))

/-- One invalid intermediate attempt suffices to reject the exact final bytes. -/
theorem rejectsInvalidAccess {c : ReleaseContract} {a : Artifact} {w : c.World}
    (hw : c.allowed w) {i : (c.profile w).Case} {e : Memory.Attempt}
    (seen : c.attempted w i a e) (invalid : ¬ Memory.Valid (c.addressLimit w) e) :
    ¬ Released c a := fun h => invalid ((h.correct w hw).2.2 i e seen)

/-- Assume/guarantee boundary composition. The bridge must establish the next
callee's precondition for the actual intermediate state, not just its type. -/
theorem callChain {S : Type} {pre mid post : S → Prop} {f g : S → S}
    (caller : ∀ s, pre s → mid (f s)) (callee : ∀ s, mid s → post (g s)) :
    ∀ s, pre s → post (g (f s)) := fun s h => callee _ (caller s h)

/-- One legal competitor in one permitted case suffices to deny release. -/
theorem rejectsDominated {c : ReleaseContract} {a b : Artifact} (w : c.World)
    (hw : c.allowed w) (i : (c.profile w).Case) (ok : c.Correct w b)
    (weak : ∀ m, c.cost w i b m ≤ c.cost w i a m)
    (strict : ∃ m, c.cost w i b m < c.cost w i a m) : ¬ Released c a := by
  obtain ⟨m, hm⟩ := strict
  exact fun h => h.pareto w hw i b ok weak m hm

structure Program (c : ReleaseContract) where
  bytes : Artifact
  certified : Released c bytes

theorem Program.correct {c : ReleaseContract} (a : Program c) (w : c.World)
    (hw : c.allowed w) : (c.profile w).correct a.bytes := (a.certified.correct w hw).1

theorem rejectsOnOneCase {p : Profile} {a b : Artifact} (i : p.Case)
    (hb : p.correct b) (h : p.cycles i b < p.cycles i a) : ¬ Pointwise p a :=
  fun cert => rejectsSlower (p := p.atCase i) hb h (cert i)

/-- Sound admission alone does not imply coverage of all promised tasks. -/
def Coverage {Task : Type} (spec : Task → ReleaseContract) : Prop := ∀ t, Nonempty (Program (spec t))

end FormLang.Runtime
