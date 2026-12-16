import FormLang.Architecture.ServiceResidentPacketChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

private theorem packet_drive {x y i} (p : Result x y i) (n : Nat) :
    drive n (entry x) = run n (entry x) := by
  by_cases h : n ≤ ticks x i
  · obtain ⟨_, left, _⟩ := p.path.cut h
    exact left.drive.trans left.run.symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le h)
  rw [Nat.add_assoc, drive_add, run_add, p.path.drive, p.path.run]
  let t : S := ⟨target x i, y⟩
  have out : exit t.pc := terminal x i
  have lower : ¬ t.pc < 0x11e5ad := by unfold exit at out; omega
  change drive (d+1) t = run (d+1) t
  rw [drive, run, advance, ite_eq_right lower, step, ite_eq_left out]
  rfl

theorem Result.prefix_run {z x y i} (p : Result x y i) (a : Gate.Accepted z x i)
    (k : Nat) (v : S) : drive k (Gate.entry z) = some v ↔
    (k < 17 ∧ Gate.run k (Gate.entry z) = some v) ∨
    (17 ≤ k ∧ run (k-17) (entry x) = some v) := by
  rcases Nat.lt_or_ge k 17 with h | h
  · obtain ⟨_, left, _⟩ := a.path.cut (Nat.le_of_lt h)
    rw [guard_drive left, left.run]
    simp only [h, Nat.not_le_of_lt h, true_and, false_and, or_false]
  · simp only [Nat.not_lt_of_le h, h, false_and, true_and, false_or]
    conv => lhs; lhs; arg 1; rw [← Nat.add_sub_of_le h]
    rw [drive_add, guard_drive a.path]
    exact iff_of_eq (congrArg (· = some v) (packet_drive p (k-17)))

theorem Result.memory {z x y i} (p : Result x y i) (a : Gate.Accepted z x i) {k v}
    (r : drive k (Gate.entry z) = some v) :
    v.cpu.m.mem = if k < 17 then z.m.mem else x.m.mem := by
  rcases (p.prefix_run a k v).mp r with ⟨h, q⟩ | ⟨h, q⟩
  · rw [ite_eq_left h]
    exact ((a.cut k).2.2 v q).2.2 h
  · rw [ite_eq_right (Nat.not_lt_of_le h)]
    exact ((p.cut (k-17)).2.2 v q).1.mem

#print axioms Result.prefix_run
#print axioms Result.memory

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
