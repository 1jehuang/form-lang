import FormLang.Architecture.ServiceResidentResumeClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)

theorem halt {origin ie u w irq p} (h : Final p) : tick origin ie u w irq p = none := by
  cases p with
  | prior p =>
    change Repeat.Final p ∧ _ at h
    rw [tick, Repeat.halt h.1]; rfl
  | stage io p =>
    change Transfer.exit p.pc at h
    rw [tick, Transfer.advance, ite_eq_left h]; rfl
  | reset io old p =>
    change Reclaim.stop p.pc at h
    unfold Reclaim.stop at h
    rw [tick, Reclaim.advance, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  | answer io p =>
    change Answer.exit p.pc at h
    rw [tick, Answer.step, ite_eq_left h]; rfl

private theorem drive_bound {origin ie u w irq n s t} (path : drive origin ie u w irq n s = some t)
    (out : Final t) (k : Nat) : drive origin ie u w irq k s ≠ none ↔ k ≤ n := by
  constructor
  · intro live
    apply Nat.le_of_not_lt
    intro gt
    apply live
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
    rw [Nat.add_assoc, drive_add, path]
    change drive origin ie u w irq (j+1) t = none
    rw [drive, halt out]
    rfl
  · intro le h
    rw [← Nat.add_sub_of_le le, drive_add, h] at path
    contradiction

theorem exact_time {origin ie u w irq n s t} (path : drive origin ie u w irq n s = some t) (out : Final t) (k : Nat) :
    (drive origin ie u w irq k s ≠ none ↔ k ≤ n) ∧
    ((∃ v, drive origin ie u w irq k s = some v ∧ Final v) ↔ k = n) ∧
    ∀ v, drive origin ie u w irq k s = some v → drive origin ie u w irq (n-k) v = some t := by
  have le := drive_bound path out k
  refine ⟨le, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨v, p, done⟩
    exact Nat.le_antisymm (le.mp (by simp [p]))
      ((drive_bound p done n).mp (by simp [path]))
  · rintro rfl
    exact ⟨t, path, out⟩
  · intro v p
    have hk := le.mp (by simp [p])
    rw [← Nat.add_sub_of_le hk, drive_add, p] at path
    exact path

#print axioms halt
#print axioms exact_time
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
