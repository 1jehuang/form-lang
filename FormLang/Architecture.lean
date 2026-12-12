import FormLang.Architecture.Core
import FormLang.Architecture.Temporal
import FormLang.Architecture.Example
import FormLang.Sys.Examples

namespace FormLang.Architecture
open Isa Sys

/-- Changing the implementation changes the type of the required evidence. -/
structure Certified {S A : Type} (D : Spec S A) (view : MSt → S) where
  program : A → Sys Unit
  checked : Implements D view program

namespace Example

def counter : Spec Nat Unit where
  init n := n = 0
  enabled _ _ := True
  next n _ m c := m = n + 1 ∧ c.get .instr = 2
  safe _ := True
  initial _ _ := trivial
  preserve _ _ _ _ _ _ _ := trivial

def implementation : Certified counter read where
  program _ := inc
  checked s _ _ _ := inc_spec s

theorem rejected (s : MSt) : ¬ Implements counter read (fun _ => mutant) :=
  fun h => mutant_fails s (h s () trivial trivial)

/-- Every dispatched counter action eventually makes the observed count larger. -/
theorem progress (x : Trace MSt) (c : Nat → Cost Res) (n : Nat)
    (runs : ∀ i, Run implementation.program (x i) () (x (i+1)) (c i)) :
    leadsTo x (fun s => read s = n) (fun s => read s > n) := by
  intro i hi
  have step : read (x (i+1)) = read (x i) + 1 :=
    (implementation.checked.refines trivial trivial (runs i)).1.1
  exact ⟨i+1, Nat.le_succ _, by omega⟩
end Example

namespace Snapshot
open Sys.Examples

/-- Protect a reserved memory word across any number of root markings. -/
def spec (reserved value : Nat) : Spec MSt Unit where
  init s := s.mem reserved = value
  safe s := s.mem reserved = value
  enabled s _ := reserved ≠ s.mem (s.regs 0)
  next s _ t c :=
    let root := s.mem (s.regs 0)
    t.mem root = 1 ∧ t.regs 16 = root ∧ (∀ j, j ≠ root → t.mem j = s.mem j) ∧
    c = mk 4 1 1 0 1
  initial _ h := h
  preserve _ _ _ _ hs ha hn := (hn.2.2.1 reserved ha).trans hs

def implementation (reserved value : Nat) : Certified (spec reserved value) id where
  program _ := do let _ ← snapshot; pure ()
  checked s _ _ _ := by
    obtain ⟨hroot, hreg, hmem, _⟩ := snapshot_spec s
    exact ⟨_, _, straight_eval (gen snapshot) rfl s, hroot, hreg, hmem, snapshot_cost⟩
end Snapshot
end FormLang.Architecture
