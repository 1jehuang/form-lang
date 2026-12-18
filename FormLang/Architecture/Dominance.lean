import FormLang.Pareto
import FormLang.Sys.Exec

namespace FormLang.Architecture.Synthesis
open Isa

private def resources : List Res := [.instr, .load, .store, .branch, .flush]

private theorem mem_resources (r : Res) : r ∈ resources := by
  cases r <;> decide

def beats (a b : Cost Res) : Bool :=
  resources.all (fun r => a.get r ≤ b.get r) &&
  resources.any (fun r => a.get r < b.get r)

theorem beats_iff (a b : Cost Res) : beats a b = true ↔ Dominates a b := by
  change beats a b = true ↔ (∀ r, a.get r ≤ b.get r) ∧ ∃ r, a.get r < b.get r
  simp [beats, mem_resources]

example : beats (mk 1 0 0 0) (mk 1 0 0 0) = false := by decide
example : beats (mk 1 1 0 0) (mk 2 0 0 0) = false := by decide
example : beats (mk 2 0 0 0) (mk 2 0 0 0 1) = true := by decide

end FormLang.Architecture.Synthesis
