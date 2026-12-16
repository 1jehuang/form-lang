import FormLang.Architecture.ServiceResidentIssueChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

/-- Classify instruction cuts in the fixed 64-bit resident projection. -/
theorem prefix_run {z x y e} (r : Packet.Checked x y e) (g : Gate.Accepted z x e.frame.owner)
    (k : Nat) (v : S) : drive k (Gate.entry z) = some v ↔
    (k < 17 ∧ Gate.run k (Gate.entry z) = some v) ∨
    (17 ≤ k ∧ k < 17 + Packet.charge e.frame ∧ Packet.run (k-17) (Packet.entry x) = some v) ∨
    (17 + Packet.charge e.frame ≤ k ∧ drive (k-(17 + Packet.charge e.frame))
      ⟨if e.frame.decode.isNone then 0x11e805 else 0x11e63a,y⟩ = some v) := by
  rcases Nat.lt_or_ge k 17 with h | h
  · obtain ⟨_,p,_⟩ := g.path.cut (Nat.le_of_lt h)
    have lt : k < 17 + Packet.charge e.frame := by omega
    simp only [h, Nat.not_le.mpr h, Nat.not_le.mpr lt, guard_drive p, p.run,
      true_and, false_and, or_false]
  rcases Nat.lt_or_ge k (17 + Packet.charge e.frame) with b | b
  · have le : k-17 ≤ Packet.ticks x e.frame.owner := by rw [r.price]; omega
    obtain ⟨_,p,_⟩ := r.result.path.cut le
    simp only [Nat.not_lt.mpr h, h, b, Nat.not_le.mpr b, false_and, false_or, true_and, or_false]
    conv => lhs; lhs; rw [← Nat.add_sub_of_le h, drive_add, guard_drive g.path]
    exact iff_of_eq (congrArg (· = some v) ((packet_drive p).trans p.run.symm))
  · simp only [Nat.not_lt.mpr h, Nat.not_lt.mpr b, b, false_and, and_false, false_or, true_and]
    conv => lhs; lhs; rw [← Nat.add_sub_of_le b, drive_add, chain r g]
    rfl

#print axioms prefix_run

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
