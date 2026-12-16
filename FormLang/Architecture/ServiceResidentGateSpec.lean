import FormLang.Architecture.ServiceResidentGateExact
import FormLang.Architecture.ServiceResidentGateNoStore

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
variable {x : XSt}

/-- The rejected path stops on the first failed test. Even malformed rows
outside the table leave memory unchanged, with no access to a ready flag. -/
theorem rejected (bad : ¬Scheduler.Guard x) :
    (outcome x).1 ≤ 16 ∧ (outcome x).2.pc = 0x11e77c ∧ (outcome x).2.cpu.m.mem = x.m.mem := by
  unfold outcome
  split
  · rename_i f
    split
    · rename_i i
      split
      · rename_i a
        split
        · rename_i b
          split
          · rename_i r
            exact (bad ⟨f,i.1,i.2,a,b,r⟩).elim
          · exact ⟨by simp,rfl,rfl⟩
        · exact ⟨by simp,rfl,rfl⟩
      · exact ⟨by simp,rfl,rfl⟩
    · exact ⟨by simp,rfl,rfl⟩
  · exact ⟨by simp,rfl,rfl⟩

theorem terminal (x : XSt) : exit (outcome x).2.pc := by
  by_cases g : Scheduler.Guard x
  · rw [good g]; exact Or.inr rfl
  exact Or.inl (rejected g).2.1

theorem accepts (t : Text x.m.mem) (h : Fits x) (a : Mapped x) :
    (run 17 (entry x) ≠ none ↔ Scheduler.Guard x) := by
  rw [((walk t h a).first (terminal x) 17).1]
  constructor
  · intro le
    apply Classical.byContradiction
    intro bad
    exact (show ¬17 ≤ 16 by decide) (Nat.le_trans le (rejected bad).1)
  · intro g
    rw [good g]; exact Nat.le_refl _

/-- All defined cuts strictly before the clear leave *all* RAM untouched,
even when the guard is going to reject. -/
theorem unchanged (t : Text x.m.mem) (h : Fits x) (a : Mapped x) {k v}
    (pre : run k (entry x) = some v) (lt : k < 17) : v.cpu.m.mem = x.m.mem := by
  by_cases g : Scheduler.Guard x
  · exact (before t a g).unchanged rfl pre (Nat.le_of_lt_succ lt)
  have w := walk t h a
  have le := (w.first (terminal x) k).1.mp (by rw [pre]; exact nofun)
  exact w.unchanged (rejected g).2.2 pre le

#print axioms rejected
#print axioms terminal
#print axioms accepts
#print axioms unchanged

end FormLang.Architecture.ServiceResidentWitnessElf.Gate