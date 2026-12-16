import FormLang.Architecture.ServiceResidentRestartDefs
import FormLang.Architecture.ServiceResidentRestartNoReplay

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

private theorem sum_sublist {xs ys : List Nat} (h : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => rw [List.sum_cons]; exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons x _ ih => rw [List.sum_cons, List.sum_cons]; exact Nat.add_le_add_left ih x

/-- Charged rows in one principal's projection may omit silent debits. -/
theorem Linked.charged {p a xs z es} (l : Linked p a xs z es) :
    (es.map Entry.charge).sum + z.account.fuel ≤ a.account.fuel ∧
    a.account.epoch + es.length ≤ z.account.epoch ∧
    (es.map fun e => Sys.KServiceLedger.tickets e.response).sum = es.length ∧
    (es.map fun e => e.post.epoch).Pairwise (· < ·) := by
  obtain ⟨js, selected, rows⟩ := l.selected
  have sub := selected.trans (granted_sub xs)
  refine ⟨?_, ?_, rows.spent, ?_⟩
  · rw [rows.charges, ← balance l.trace]
    exact Nat.add_le_add_right (sum_sublist (sub.map (fun j => price j.q))) _
  · have len := congrArg List.length rows.balances
    have count := congrArg List.length (tickets l.trace)
    simp only [List.length_map, List.length_range'] at len count
    rw [l.trace.meter.2.1, len, ← count]
    exact Nat.add_le_add_left sub.length_le _
  · rw [show (fun e : Entry => e.post.epoch) = Account.epoch ∘ Entry.post from rfl, ← List.map_map]
    rw [rows.balances, List.map_map]
    apply List.pairwise_map.mpr
    apply ((increasing l.trace).sublist sub).imp
    intro j k h
    change j.after.epoch < k.after.epoch
    rw [j.debited.2.1, k.debited.2.1]
    exact Nat.succ_lt_succ h

#print axioms Linked.charged

end FormLang.Architecture.ServiceResident.Grant.Restart
