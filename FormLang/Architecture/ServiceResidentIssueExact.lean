import FormLang.Architecture.ServiceResidentIssueChain
import FormLang.Architecture.ServiceResidentIssueCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
private theorem drive_stopped {s t : S} {n k : Nat} (h : drive n s = some t)
    (out : exit t.pc) (lt : n < k) : drive k s = none := by
  have lower : ¬ t.pc < 0x11e63a := by unfold exit at out; omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [Nat.add_assoc, drive_add, h]
  change drive (d+1) t = none
  rw [drive, advance, ite_eq_right lower, step, ite_eq_left out]
  rfl

/-- Exact first exit and resumption for any terminal resident issue projection. -/
theorem first {s t : S} {n} (h : drive n s = some t) (out : exit t.pc) (k : Nat) :
    (drive k s ≠ none ↔ k ≤ n) ∧
    ((∃ v, drive k s = some v ∧ exit v.pc) ↔ k = n) ∧
    ∀ v, drive k s = some v → drive (n-k) v = some t := by
  have split (le : k ≤ n) : (drive k s).bind (drive (n-k)) = some t := by
    rw [← drive_add, Nat.add_sub_of_le le, h]
  have bound : drive k s ≠ none ↔ k ≤ n := by
    constructor
    · exact fun ok => Nat.le_of_not_gt fun lt => ok (drive_stopped h out lt)
    · intro le fail
      have bad := split le
      rw [fail] at bad
      cases bad
  refine ⟨bound, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨v, hv, ended⟩
    apply Nat.le_antisymm (bound.mp (by rw [hv]; exact nofun))
    apply Nat.le_of_not_gt
    intro lt
    have bad := h.symm.trans (drive_stopped hv ended lt)
    contradiction
  · rintro rfl
    exact ⟨t, h, out⟩
  · intro v hv
    have tail := split (bound.mp (by rw [hv]; exact nofun))
    rw [hv] at tail
    exact tail

#print axioms first

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
