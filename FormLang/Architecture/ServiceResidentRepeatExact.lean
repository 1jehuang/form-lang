import FormLang.Architecture.ServiceResidentRepeatClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)

theorem halt {origin ie u w irq p} (h : Final p) : tick origin ie u w irq p = none := by
  cases p with
  | prior p =>
    change Refill.Final p ∧ _ at h
    rw [tick, Refill.halt h.1]; rfl
  | scan io p =>
    change Advance.Terminal p ∧ _ at h
    have stop := (Advance.first
      (n := 0) (s := p) (t := p) rfl h.1 1).1
    rw [tick]
    cases e : Advance.step p with
    | none => rfl
    | some q =>
      exfalso
      apply Nat.not_succ_le_zero 0
      apply stop.mp
      rw [Advance.run, e]
      exact nofun
  | issue io p =>
    have stop := (Issue.first
      (n := 0) (s := p) (t := p) rfl h 1).1
    rw [tick]
    cases e : Issue.advance p with
    | none => rfl
    | some q =>
      exfalso
      apply Nat.not_succ_le_zero 0
      apply stop.mp
      rw [Issue.drive, e]
      exact nofun
  | failed p =>
    have stop := (Refusal.first (x := origin) (ie := ie) (st := u) (d := w) (f := irq)
      (n := 0) (s := p) (t := p) rfl h 1).1
    rw [tick]
    cases e : Refusal.step origin ie u w irq p with
    | none => rfl
    | some q =>
      exfalso
      apply Nat.not_succ_le_zero 0
      apply stop.mp
      rw [Refusal.run, e]
      exact nofun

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
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
