import FormLang.Architecture.ServiceResidentCustodyHistory
import FormLang.Architecture.ServiceResidentCustodyObserved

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

private theorem complement {α : Type} (cost : α → Nat) {fs es : List α} (h : fs.Sublist es)
    (unique : es.Nodup) :
    ∃ xs : List α, xs.Sublist es ∧ fs.length + xs.length = es.length ∧
      (fs.map cost).sum + (xs.map cost).sum = (es.map cost).sum ∧
      ∀ e, e ∈ xs ↔ e ∈ es ∧ e ∉ fs := by
  induction h with
  | slnil => exact ⟨[], .slnil, rfl, rfl, by simp⟩
  | cons x tl ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    obtain ⟨xs, sub, len, total, mem⟩ := ih tail
    refine ⟨x :: xs, sub.cons_cons x, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega
    · intro e
      by_cases eq : e = x
      · subst e
        simp [show x ∉ _ from fun h => fresh (tl.subset h)]
      · simpa [eq] using mem e
  | cons_cons x _ ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    obtain ⟨xs, sub, len, total, mem⟩ := ih tail
    refine ⟨xs, sub.cons x, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega
    · intro e
      by_cases eq : e = x
      · subst e
        simp [show x ∉ xs from fun h => fresh (sub.subset h)]
      · simpa [eq] using mem e

theorem missing {p a ps z es fs} (ok : replay p a ps = some z) (s : Supplied ps es) (t : Observed ps fs) :
    ∃ absent : List Entry, absent.Sublist es ∧ fs.length + absent.length = es.length ∧
      (fs.map Entry.charge).sum + (absent.map Entry.charge).sum = (es.map Entry.charge).sum ∧
      ∀ e, e ∈ absent ↔ e ∈ es ∧ e ∉ fs := by
  obtain ⟨xs,audit⟩ := Grant.Restart.execute ok
  have order := (audit.prefixes es s.charged).charged.2.2.2
  apply complement Entry.charge (s.includes t ok)
  exact (List.pairwise_map.mp order).imp (fun {x y} lt eq => by subst y; exact Nat.lt_irrefl _ lt)

#print axioms missing

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
