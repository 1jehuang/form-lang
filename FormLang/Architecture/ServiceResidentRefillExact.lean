import FormLang.Architecture.ServiceResidentRefillClock
import FormLang.Architecture.ServiceResidentRenewExact
import FormLang.Architecture.ServiceResidentRelayFirst


namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)

theorem halt {origin ie st d irq s} (h : Final s) : tick origin ie st d irq s = none := by
  cases s with
  | read t =>
    rw [tick, Relay.stop (show Relay.Terminal t from h)]
    rfl
  | prior p =>
    change Notify.Final p ∧ _ at h
    have stop := (Renew.exact_time (origin := origin) (ie := ie) (st := st)
      (d := d) (irq := irq) (n := 0) (s := p) (t := p) rfl h.1 1).1
    rw [tick]
    cases e : Renew.tick origin ie st d irq p with
    | none => rfl
    | some w =>
      exfalso
      apply Nat.not_succ_le_zero 0
      apply stop.mp
      rw [Renew.drive, e]
      exact nofun

private theorem drive_bound {origin ie st d irq n s t} (path : drive origin ie st d irq n s = some t)
    (out : Final t) (k : Nat) : drive origin ie st d irq k s ≠ none ↔ k ≤ n := by
  constructor
  · intro live
    apply Nat.le_of_not_lt
    intro gt
    apply live
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
    rw [Nat.add_assoc, drive_add, path]
    change drive origin ie st d irq (j+1) t = none
    rw [drive, halt out]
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

#print axioms halt
#print axioms exact_time
end FormLang.Architecture.ServiceResidentWitnessElf.Refill
