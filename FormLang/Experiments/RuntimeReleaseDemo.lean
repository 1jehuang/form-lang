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

end FormLang.Experiments.RuntimeReleaseDemo
