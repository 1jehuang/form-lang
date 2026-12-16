import FormLang.Architecture.ServiceResidentPacketChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

private theorem drive_stopped {s t : S} {n k : Nat} (h : drive n s = some t)
    (out : exit t.pc) (lt : n < k) : drive k s = none := by
  have lower : ¬ t.pc < 0x11e5ad := by unfold exit at out; omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [Nat.add_assoc, drive_add, h]
  change drive (d+1) t = none
  rw [drive, advance, ite_eq_right lower, step, ite_eq_left out]
  rfl

/-- Exact first exit and resumption for the resident projection's instruction clock. -/
theorem Result.first {z x y i} (p : Result x y i) (a : Gate.Accepted z x i) (k : Nat) :
    (drive k (Gate.entry z) ≠ none ↔ k ≤ 17 + ticks x i) ∧
    ((∃ v, drive k (Gate.entry z) = some v ∧ exit v.pc) ↔ k = 17 + ticks x i) ∧
    ∀ v, drive k (Gate.entry z) = some v →
      drive (17 + ticks x i - k) v = some ⟨target x i,y⟩ := by
  have run := p.chain a
  have split (le : k ≤ 17 + ticks x i) :
      (drive k (Gate.entry z)).bind (drive (17 + ticks x i - k)) = some ⟨target x i,y⟩ := by
    rw [← drive_add, Nat.add_sub_of_le le, run]
  have bound : drive k (Gate.entry z) ≠ none ↔ k ≤ 17 + ticks x i := by
    constructor
    · exact fun h => Nat.le_of_not_gt fun lt => h (drive_stopped run (terminal x i) lt)
    · intro le h
      have bad := split le
      rw [h] at bad
      cases bad
  refine ⟨bound, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨v, hv, out⟩
    apply Nat.le_antisymm (bound.mp (by rw [hv]; exact nofun))
    apply Nat.le_of_not_gt
    intro lt
    have bad := run.symm.trans (drive_stopped hv out lt)
    contradiction
  · rintro rfl
    exact ⟨_, run, terminal x i⟩
  · intro v hv
    have tail := split (bound.mp (by rw [hv]; exact nofun))
    rw [hv] at tail
    exact tail

#print axioms Result.first

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
