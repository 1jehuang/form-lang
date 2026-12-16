import FormLang.Architecture.ServiceResidentIssueExecution
import FormLang.Architecture.ServiceResidentIssuePrice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Request Account)

private theorem fullPrice {x e y w} (a : Execution x e y w) (h : e.frame.decode ≠ none) :
    Packet.charge e.frame = 27 := by
  obtain ⟨tag, sized, size, _⟩ := (Packet.wire a.parsed.row).mp h
  rw [← a.parsed.price]
  simp [Packet.ticks, Nat.ne_of_lt a.parsed.seq, tag, sized, size]

private theorem paid (b : Account) (q : Request) :
    34 ≤ 17 + 27 + charge b (some q) ∧ 17 + 27 + charge b (some q) ≤ 127 ∧
    (17 + 27 + charge b (some q) = 127 ↔ ∃ r, Admission.decideRow bankLayout b (some q) = .run r) := by
  simp only [charge, cost, Admission.decideRow, bankLayout]
  by_cases t : q.epoch = 2^64-1
  · simp [t]
  simp only [t, false_or, ite_false]
  repeat' split
  all_goals simp

/-- Instruction count in the fixed 64-bit resident projection. -/
theorem duration {x e y w} (a : Execution x e y w) :
    34 ≤ elapsed x e ∧ elapsed x e ≤ 127 ∧ (elapsed x e = 127 ↔ ∃ q, choice x e = .run q) := by
  rw [elapsed, ticks, choice, Admission.choose, Admission.parsed a.parsed.row]
  cases h : e.frame.decode with
  | none =>
    have p : 15 ≤ Packet.charge e.frame ∧ Packet.charge e.frame ≤ 27 := by
      simp only [Packet.charge]
      split <;> first | decide | (split <;> decide)
    simp [charge, Admission.decideRow] <;> omega
  | some q =>
    rw [fullPrice a (by simp [h])]
    exact paid (current x e) q

theorem malformed {x e y w} (a : Execution x e y w) (h : e.frame.decode = none) :
    w.m.mem = x.m.mem ∧ w.r 6 = 0 ∧ w.r 8 = 0 := by
  have reject : choice x e = .reject := by
    rw [choice, Admission.choose, Admission.parsed a.parsed.row, h]; rfl
  have result := a.result
  rw [reject] at result
  rw [a.mem, reject, backing, h]
  exact ⟨rfl, result⟩

#print axioms duration
#print axioms malformed

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
