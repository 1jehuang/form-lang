import FormLang.Architecture.ServiceResidentAdvanceClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

private theorem drive_bound {origin ie st d irq n s t} (path : drive origin ie st d irq n s = some t)
    (out : Final t) (k : Nat) : drive origin ie st d irq k s ≠ none ↔ k ≤ n := by
  have halt : tick origin ie st d irq t = none := by
    cases t with
    | wire v =>
      have stop := (Refusal.first (x := origin) (ie := ie) (st := st) (d := d)
        (f := irq) (n := 0) (s := v) (t := v) rfl out 1).1
      rw [tick]
      cases e : Refusal.step origin ie st d irq v with
      | none => rfl
      | some w =>
        exfalso
        apply Nat.not_succ_le_zero 0
        apply stop.mp
        rw [Refusal.run, e]
        exact nofun
    | scan _ v =>
      have stop := (first (n := 0) (s := v) (t := v) rfl out 1).1
      rw [tick]
      cases e : step v with
      | none => rfl
      | some w =>
        exfalso
        apply Nat.not_succ_le_zero 0
        apply stop.mp
        rw [run, e]
        exact nofun
  constructor
  · intro live
    apply Nat.le_of_not_lt
    intro gt
    apply live
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
    rw [Nat.add_assoc, drive_add, path]
    change drive origin ie st d irq (j+1) t = none
    rw [drive, halt]
    rfl
  · intro le h
    rw [← Nat.add_sub_of_le le, drive_add, h] at path
    contradiction

theorem exact_time {origin ie st d irq n s t} (h : drive origin ie st d irq n s = some t) (endAt : Final t) (k : Nat) :
    (drive origin ie st d irq k s ≠ none ↔ k ≤ n) ∧
    ((∃ u, drive origin ie st d irq k s = some u ∧ Final u) ↔ k = n) ∧
    ∀ u, drive origin ie st d irq k s = some u → drive origin ie st d irq (n-k) u = some t := by
  have le := drive_bound h endAt k
  refine ⟨le, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, p, done⟩
    exact Nat.le_antisymm (le.mp (by simp [p]))
      ((drive_bound p done n).mp (by simp [h]))
  · rintro rfl
    exact ⟨t, h, endAt⟩
  · intro u p
    have hk := le.mp (by simp [p])
    rw [← Nat.add_sub_of_le hk, drive_add, p] at h
    exact h

#print axioms exact_time
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
