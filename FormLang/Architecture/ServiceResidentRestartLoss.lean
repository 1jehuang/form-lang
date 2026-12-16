import FormLang.Architecture.ServiceResidentRestartDefs
import FormLang.Architecture.ServiceResidentRestartExact
import FormLang.Architecture.ServiceResidentRestartRowBounds

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

private theorem complement {α : Type} (cost : α → Nat) {xs ys : List α} (h : xs.Sublist ys) :
    ∃ zs : List α, zs.Sublist ys ∧ xs.length + zs.length = ys.length ∧
      (xs.map cost).sum + (zs.map cost).sum = (ys.map cost).sum := by
  induction h with
  | slnil => exact ⟨[], .slnil, rfl, rfl⟩
  | cons x _ ih =>
    obtain ⟨zs, sub, len, total⟩ := ih
    refine ⟨x :: zs, .cons_cons x sub, ?_, ?_⟩
    · rw [List.length_cons, List.length_cons, ← Nat.add_assoc, len]
    · simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_left_comm, total]
  | cons_cons x _ ih =>
    obtain ⟨zs, sub, len, total⟩ := ih
    refine ⟨zs, .cons x sub, ?_, ?_⟩
    · rw [List.length_cons, List.length_cons, Nat.add_right_comm, len]
    · simp only [List.map_cons, List.sum_cons, Nat.add_assoc, total]

/-- Paid jobs absent from this principal's projected rows, including silent debits,
account exactly for both gaps. This says nothing about delivery. -/
theorem Linked.loss {p a xs z es} (l : Linked p a xs z es) :
    ∃ absent : List Job, absent.Sublist (xs.filterMap paid) ∧
      a.account.epoch + es.length + absent.length = z.account.epoch ∧
      (es.map Entry.charge).sum + (absent.map (fun j => price j.q)).sum +
        z.account.fuel = a.account.fuel := by
  obtain ⟨js, selected, rows⟩ := l.selected
  obtain ⟨absent, sub, len, total⟩ :=
    complement (fun j : Job => price j.q) (selected.trans (granted_sub xs))
  refine ⟨absent, sub, ?_, ?_⟩
  · have visible := congrArg List.length rows.balances
    have count := congrArg List.length (tickets l.trace)
    simp only [List.length_map, List.length_range'] at visible count
    rw [Nat.add_assoc, visible, len, count, l.trace.meter.2.1]
  · rw [rows.charges, total, balance l.trace]

#print axioms Linked.loss

end FormLang.Architecture.ServiceResident.Grant.Restart
