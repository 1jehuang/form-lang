import FormLang.Stack
import FormLang.Tactics

/-!
# Worked example: bulk copy, optimal at its layer and on the machine

Machine `M`: copies one word (`word`, 1 copy) or makes a syscall (`sys`).
Layer `Bulk` adds `block8`, copying 8 words, implemented as 8 machine copies.
We prove, with no assumptions:
* the implementation is exact and cost-complete (ε = 0);
* copying `8n` words costs exactly `8n` copies and `0` syscalls;
* no program at all can copy `8n` words with fewer copies (lower bound);
* hence `rep n block8` is optimal at `Bulk`, and its compilation is optimal on `M`.
-/

namespace FormLang.Example

inductive Res | copy | sys deriving DecidableEq

def c (copies syscalls : Nat) : Cost Res := ⟨fun | .copy => copies | .sys => syscalls⟩

inductive MOp | word | sys
inductive BOp | word | block8 | sys

abbrev M : Iface Res where
  Op := MOp
  St := Nat
  step
    | .word, s => (s + 1, c 1 0)
    | .sys, s => (s, c 0 1)

abbrev Bulk : Iface Res where
  Op := BOp
  St := Nat
  step
    | .word, s => (s + 1, c 1 0)
    | .block8, s => (s + 8, c 8 0)
    | .sys, s => (s, c 0 1)

def bulkImpl : Impl Bulk M where
  abs s := s
  code
    | .word => .op MOp.word
    | .block8 => .rep 8 (.op MOp.word)
    | .sys => .op MOp.sys
  exact o t := by
    cases o
    · exact ⟨rfl, rfl⟩
    · refine ⟨rfl, Cost.ext (funext fun r => ?_)⟩
      cases r <;> rfl
    · exact ⟨rfl, rfl⟩

theorem bulk_complete : bulkImpl.Complete :=
  bulkImpl.complete_of_ops (fun s => s) (fun _ => rfl) (fun _ => rfl)
    (fun | .word => .op BOp.word | .sys => .op BOp.sys)
    (fun o t => by cases o <;> exact ⟨rfl, Cost.le_refl _⟩)

/-- Copy `8n` words. -/
def spec (n : Nat) : Nat → Nat → Prop := fun s s' => s' = s + 8 * n

def copyBlocks (n : Nat) : Prog Bulk.Op Bulk.St := .rep n (.op .block8)

theorem copyBlocks_exact (n : Nat) (s : Nat) :
    post Bulk (copyBlocks n) s = s + 8 * n ∧ cost Bulk (copyBlocks n) s = c (8 * n) 0 := by
  induction n generalizing s with
  | zero => exact ⟨rfl, Cost.ext (funext fun r => by cases r <;> rfl)⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (s + 8)
    refine ⟨?_, ?_⟩
    · show post Bulk (copyBlocks n) (s + 8) = _
      rw [h1]; show s + 8 + 8 * n = s + 8 * (n + 1); rw [Nat.mul_succ]; omega
    · show c 8 0 + cost Bulk (copyBlocks n) (s + 8) = _
      rw [h2]
      exact Cost.ext (funext fun r => by cases r <;> simp [c] <;> omega)

theorem copyBlocks_meets (n : Nat) : Meets Bulk (spec n) (copyBlocks n) :=
  fun s => (copyBlocks_exact n s).1

/-- **Lower bound**: any program over `Bulk` that copies `8n` words performs at
least `8n` copies. Proven over every program, by a potential argument. -/
theorem copy_lower_bound (n : Nat) : LowerBound Bulk (spec n) (fun _ => c (8 * n) 0) := by
  intro Q hQ s r
  have hp := potential_bound Bulk.step (fun s => s) .copy
    (fun o s => by cases o <;> simp [c] <;> omega) Q s
  have hq : (exec Bulk.step Q s).1 = s + 8 * n := hQ s
  cases r
  · show 8 * n ≤ (exec Bulk.step Q s).2.get .copy
    generalize exec Bulk.step Q s = x at *
    simp only at hp hq
    omega
  · exact Nat.zero_le _

theorem copyBlocks_optimal (n : Nat) : Optimal Bulk (spec n) (copyBlocks n) :=
  optimal_of_gap_zero (copy_lower_bound n) (copyBlocks_meets n) (fun s r => by
    rw [(copyBlocks_exact n s).2]; cases r <;> simp [c])

def stack : Tower Bulk M := .cons bulkImpl bulk_complete (.base M)

/-- **End to end**: the compiled program is optimal on the machine. -/
theorem copyBlocks_optimal_on_machine (n : Nat) :
    Optimal M (stack.flatten.pull (spec n)) (stack.flatten.compile (copyBlocks n)) :=
  stack.optimal_on_machine (copyBlocks_optimal n)

end FormLang.Example
