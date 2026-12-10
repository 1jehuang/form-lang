import FormLang.Runtime

/-! A toy target, not a real chip. Opcodes 1 and 2 both copy the input to
output. Each emits one execution event, but its latency depends on the fixed
profile. Opcode 0 halts. Only a single copy followed by halt is a legal,
terminating implementation of the copy contract on this target. -/
namespace FormLang.Experiments.RuntimeReleaseDemo
open FormLang.Runtime

abbrev Bytes := List UInt8

def first : Bytes := [1, 0]
def second : Bytes := [2, 0]

/-- Complete terminating executions of the toy ISA for the copy contract. -/
inductive Copies : Bytes → Prop
  | viaFirst : Copies first
  | viaSecond : Copies second

/-- Each byte costs one event. The preferred copy and halt take one abstract
cycle each, whereas the nonpreferred copy takes three cycles. -/
def model (preferred : UInt8) : Policy where
  correct := Copies
  cycles bs := (bs.map (fun b => if b == 0 || b == preferred then 1 else 3)).sum

def policy := model 1
def alternate := model 2

theorem equalEventCount : first.length = second.length := rfl

theorem cert : Certificate policy first where
  correct := Copies.viaFirst
  fastest := by intro other h; cases h <;> decide

theorem slowerCorrect : policy.correct second := Copies.viaSecond

theorem slowerCannotPass : ¬ Certificate policy second := by
  intro h
  exact (by decide : ¬ policy.cycles second ≤ policy.cycles first)
    (h.fastest first Copies.viaFirst)

theorem missingHaltCannotPass : ¬ Certificate policy [1] := by
  intro h
  have hc : Copies [1] := h.correct
  cases hc

theorem alternateCert : Certificate alternate second where
  correct := Copies.viaSecond
  fastest := by intro other h; cases h <;> decide

theorem wrongProfileInsufficient :
    Certificate alternate second ∧ ¬ Certificate policy second :=
  ⟨alternateCert, slowerCannotPass⟩

theorem noCommonWinner : ¬ ∃ bs, Certificate policy bs ∧ Certificate alternate bs := by
  rintro ⟨bs, a, b⟩
  have hc : Copies bs := a.correct
  cases hc with
  | viaFirst =>
    exact (by decide : ¬ alternate.cycles first ≤ alternate.cycles second)
      (b.fastest second Copies.viaSecond)
  | viaSecond => exact slowerCannotPass a

/-- Two equally weighted inputs. The long input doubles opcode latencies. -/
inductive Input where
  | short
  | long

def releaseProfile : Profile where
  Case := Input
  nonempty := ⟨.short⟩
  correct := Copies
  cycles i bs := match i with
    | .short => policy.cycles bs
    | .long => 2 * policy.cycles bs

theorem singleWorldCert : Pointwise releaseProfile first := by
  intro i
  constructor
  · exact Copies.viaFirst
  · intro other h
    change Copies other at h
    cases i <;> cases h <;> decide

/-- Toy documentation leaves the common per-case overhead unspecified. -/
def documented : HardwareContract where
  World := Input → Nat
  allowed := fun _ => True
  consistent := ⟨fun _ => 0, trivial⟩
  profile overhead := { releaseProfile with cycles := fun i bs => releaseProfile.cycles i bs + overhead i }

theorem releaseCert : Guaranteed documented first := by
  intro overhead _ i
  exact ⟨(singleWorldCert i).correct, fun other h => Nat.add_le_add_right
    ((singleWorldCert i).fastest other h) (overhead i)⟩

/-- The toy external interval includes a common entry/exit charge in the
cycle metric. Encoded bytes have no boundary surcharge. -/
inductive Metric where
  | cycles | size

/-- The toy has two disjoint one-byte cells. Its input is initialized and
read-only, and its output is write-only. Both cases use this same layout. -/
def inputCell : Memory.Region :=
  ⟨1, 0, 1, true, true, false, false, fun addr => addr = 0⟩

def outputCell : Memory.Region :=
  ⟨2, 1, 1, true, false, true, false, fun _ => False⟩

def loadInput : Memory.Attempt := ⟨inputCell, 1, 0, 1, 1, .read⟩
def storeOutput : Memory.Attempt := ⟨outputCell, 2, 1, 1, 1, .write⟩

/-- Each reachable copy reads input and writes output. Halt, illegal opcodes
and end of code stop execution without a data access. Even an unterminated
copy prefix therefore exposes its attempts. -/
def attempts : Bytes → Memory.Attempt → Prop
  | [], _ => False
  | op :: rest, e => (op = 1 ∨ op = 2) ∧
      (e = loadInput ∨ e = storeOutput ∨ attempts rest e)

theorem attemptsValid {bs : Bytes} {e : Memory.Attempt} (h : attempts bs e) :
    Memory.Valid 2 e := by
  induction bs with
  | nil => exact False.elim h
  | cons op rest ih =>
    rcases h.2 with rfl | rfl | later
    · simp [Memory.Valid, loadInput, inputCell]
    · simp [Memory.Valid, storeOutput, outputCell]
    · exact ih later

/-- Toy reference specification in release observables: both input cases,
all byte strings, any shared per-case overhead, and a terminating boundary. -/
def referenceView (overhead : Input → Nat) : WorldView Metric where
  profile := { releaseProfile with cycles := fun i bs => releaseProfile.cycles i bs + overhead i }
  attempted := fun _ => attempts
  addressLimit := 2
  behaves := fun _ bs => Copies bs
  cost := fun i bs m => match m with
    | .cycles => releaseProfile.cycles i bs + overhead i
    | .size => bs.length
  body := fun i bs m => match m with | .cycles => releaseProfile.cycles i bs | .size => bs.length
  glue := fun i _ m => match m with | .cycles => overhead i | .size => 0
  boundaryOK := fun _ bs => bs.getLast? = some 0

def releasePolicy : ReleaseContract where
  toHardwareContract := documented
  Metric := Metric
  metricsNonempty := ⟨.cycles⟩
  attempted _ _ := attempts
  addressLimit _ := 2
  behaves _ _ bs := Copies bs
  cost w i bs m := match m with
    | .cycles => (documented.profile w).cycles i bs
    | .size => bs.length
  body _ i bs m := match m with
    | .cycles => releaseProfile.cycles i bs
    | .size => bs.length
  glue w i _ m := match m with
    | .cycles => w i
    | .size => 0
  boundaryOK _ _ bs := bs.getLast? = some 0
  runtimeMinimum := true
  reference v := ∃ overhead, referenceView overhead = v

theorem fullCert : Released releasePolicy first where
  hardwareExact := by
    intro v
    exact ⟨fun ⟨w,h⟩ => ⟨w,trivial,h⟩, fun ⟨w,_,h⟩ => ⟨w,h⟩⟩
  correct := fun _ _ => ⟨Copies.viaFirst, (fun _ => Copies.viaFirst),
    fun _ _ h => attemptsValid h⟩
  pareto := by
    intro w hw i b hb _ m
    cases m with
    | cycles => exact Nat.not_lt_of_ge ((releaseCert w hw i).fastest b hb.1)
    | size =>
      have h : Copies b := hb.1
      change ¬ b.length < first.length
      cases h <;> decide
  boundary := by intros; rfl
  accounted := by intro w _ i m; cases m <;> rfl
  runtime := fun _ w hw i b hb => (releaseCert w hw i).fastest b hb.1
  safetyFree := fun _ _ b hb => ⟨b, ⟨hb.1, hb.2, fun _ _ h => attemptsValid h⟩,
    fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- Now opcode 2 wins on the short input, but opcode 1 still wins on the long one. -/
def crossover : Profile where
  Case := Input
  nonempty := ⟨.short⟩
  correct := Copies
  cycles i bs := match i with
    | .short => alternate.cycles bs
    | .long => 2 * policy.cycles bs

/-- Summing both cycle counts ranks artifacts just as their exact mean does. -/
def total : Policy where
  correct := Copies
  cycles bs := crossover.cycles Input.short bs + crossover.cycles Input.long bs

theorem aggregateCert : Certificate total first where
  correct := Copies.viaFirst
  fastest := by intro other h; cases h <;> decide

/-- The totals are 8 versus 10, but the short input takes 4 versus 2. -/
theorem aggregateHidesLoss : total.cycles first < total.cycles second ∧
    crossover.cycles Input.short second < crossover.cycles Input.short first := by decide

theorem aggregateWinnerCannotPass : ¬ Pointwise crossover first := by
  intro h
  exact rejectsSlower (a := first) (p := crossover.atCase Input.short) Copies.viaSecond
    aggregateHidesLoss.2 (h Input.short)

/-- Neither implementation passes the per-input gate for this profile. -/
theorem crossoverHasNoWinner : ¬ ∃ bs, Pointwise crossover bs := by
  rintro ⟨bs, h⟩
  have ok : Copies bs := (h Input.short).correct
  cases ok with
  | viaFirst => exact aggregateWinnerCannotPass h
  | viaSecond =>
    exact rejectsSlower (a := second) (p := crossover.atCase Input.long) Copies.viaFirst
      (by decide) (h Input.long)

end FormLang.Experiments.RuntimeReleaseDemo
