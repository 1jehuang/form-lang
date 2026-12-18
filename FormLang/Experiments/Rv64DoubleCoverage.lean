import FormLang.Backend.Rv64Proof
import FormLang.Sys.Core

/-! A task-specific positive control for native completeness. The contract
is an in-place doubling of Form r0 (= RV x5), for *all* no-overflow inputs,
using ordinary return-to-ECALL as the common endpoint. The cost is retired
RV instructions from PC 0 up to but not including ECALL, not cycles or ELF size.
Competitors are arbitrary lists of the existing modeled RV instructions, not
only compiler outputs. No instruction encoding correctness assumption is used
to infer hardware timing. -/
namespace FormLang.Experiments.Rv64DoubleCoverage
open FormLang FormLang.Sys FormLang.Isa FormLang.Backend.Rv64

def src := gen (setAdd (arg 0) (arg 0) (arg 0))
def code := compile src
def native : List RInstr := [.add 5 5 5, .ecall]

theorem actual_lowering : lowerA code = .ok native := rfl
theorem actual_words : lower code = .ok [0x005282b3, 0x00000073] := rfl

def Fits (t : RSt) := t.rd 5 + t.rd 5 < 2^64
def answer (t : RSt) := t.set 5 (t.rd 5 + t.rd 5)
def Returns (p : List RInstr) (t : RSt) (n : Nat) :=
  ∃ pc, RSteps p 0 t pc (answer t) n ∧ fetchR p pc = some .ecall

theorem ours (t : RSt) (ok : Fits t) : Returns native t 1 := by
  refine ⟨1, ?_, rfl⟩
  have h := RSteps.one (P := native) (pc := 0) (t := t) (i := .add 5 5 5)
    (pc' := 1) (by rfl) (by rfl)
  have eqn := wr_nat ok
  push_cast at eqn
  simpa [exec1, answer, eqn] using h

private theorem stuck {p : List RInstr} {t u : RSt} {pc n}
    (halt : fetchR p 0 = some .ecall) (h : RSteps p 0 t pc u n) : u = t := by
  cases h with
  | refl => rfl
  | step hf hn _ => rw [halt] at hf; cases hf; contradiction

private theorem zero_pc {p : List RInstr} {a b : Int} {t u : RSt}
    (h : RSteps p a t b u 0) : a = b := by cases h; rfl

/-- One valid input must change state. Therefore an implementation correct on
all inputs cannot put ECALL at entry, even on inputs where doubling is a no-op. -/
theorem competitor_floor {p : List RInstr}
    (correct : ∀ t, Fits t → ∃ n, Returns p t n) {t n} (run : Returns p t n) : 1 ≤ n := by
  rcases run with ⟨pc, steps, halt⟩
  by_cases hz : 1 ≤ n
  · exact hz
  have : n = 0 := by omega
  subst n
  have eqpc := zero_pc steps
  subst pc
  let one : RSt := ⟨fun _ => 1, fun _ => 0⟩
  obtain ⟨_, _, other, _⟩ := correct one (by change 1 + 1 < 2^64; decide)
  have bad := congrArg (fun u : RSt => u.rd 5) (stuck halt other)
  change 2 = 1 at bad
  contradiction

/-- Coverage for this task, including for every run of each globally correct
competitor. This is not `Impl.Complete` for the full language. -/
theorem taskCoverage {p : List RInstr} (correct : ∀ t, Fits t → ∃ n, Returns p t n)
    (t : RSt) (ok : Fits t) (n : Nat) (run : Returns p t n) :
    lowerA code = .ok native ∧ Returns native t 1 ∧ 1 ≤ n :=
  ⟨actual_lowering, ours t ok, competitor_floor correct run⟩
end FormLang.Experiments.Rv64DoubleCoverage
