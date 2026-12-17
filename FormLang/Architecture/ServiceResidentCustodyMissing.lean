import FormLang.Architecture.ServiceResidentCustodyHistory

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)

private theorem complement {α : Type} (cost : α → Nat) {fs es : List α} (h : fs.Sublist es) :
    ∃ xs : List α, xs.Sublist es ∧ fs.length + xs.length = es.length ∧
      (fs.map cost).sum + (xs.map cost).sum = (es.map cost).sum ∧
      ∀ e, e ∈ es ↔ e ∈ fs ∨ e ∈ xs := by
  induction h with
  | slnil => exact ⟨[], .slnil, rfl, rfl, by simp⟩
  | cons x _ ih =>
    obtain ⟨xs, sub, len, total, mem⟩ := ih
    refine ⟨x :: xs, sub.cons_cons x, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega
    · intro e; simp only [List.mem_cons, mem, or_left_comm]
  | cons_cons x _ ih =>
    obtain ⟨xs, sub, len, total, mem⟩ := ih
    refine ⟨xs, sub.cons x, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega
    · intro e; simp only [List.mem_cons, mem, or_assoc]

theorem missing {p a ps z es fs} (ok : replay p a ps = some z) (s : Supplied ps es) (t : Observed ps fs) :
    ∃ absent : List Entry, absent.Sublist es ∧ fs.length + absent.length = es.length ∧
      (fs.map Entry.charge).sum + (absent.map Entry.charge).sum = (es.map Entry.charge).sum ∧
      ∀ e, e ∈ es ↔ e ∈ fs ∨ e ∈ absent :=
  complement Entry.charge (s.includes t ok)

#print axioms missing

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
