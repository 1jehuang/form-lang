import FormLang.Architecture.ServiceResidentRestartDefs
import FormLang.Architecture.ServiceResidentRestartSelected

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KReservation (settled)
open Sys.KServiceRecovery (Run World Nonrollback grants reply)

/-- Realize the selected rows in a principal's projected history. `send` filters
abstract replies only, without asserting authentication or physical delivery. -/
theorem Linked.recover {p a xs z es} (l : Linked p a xs z es) (send : Job → Bool)
    {w : World} (start : w p = .idle (settled a.account)) :
    ∃ js ev u, js.Sublist (xs.filterMap granted) ∧ Rows p es js ∧ Sys.KServiceRecovery.Run w ev u ∧
      Nonrollback p ev ∧ u p = .idle (settled z.account) ∧
      grants p ev = xs.filterMap Record.approval ∧
      ev.filterMap finished = js.map (fun j => (j,answer j)) ∧
      ev.filterMap reply = (js.filter send).map (fun j => (p,answer j)) ∧
      (send = (fun _ => true) → (ev.filterMap reply).map Prod.snd = es.map Entry.response) := by
  obtain ⟨js, sub, rows⟩ := l.selected
  obtain ⟨ev, u, run, keep, last, paid, done, sent⟩ := select l.trace sub send start
  refine ⟨js, ev, u, sub, rows, run, keep, last, paid, done, sent, ?_⟩
  intro allSent
  rw [sent, allSent, List.filter_eq_self.mpr (by intros; rfl), rows.results, List.map_map]
  rfl

#print axioms Linked.recover
end FormLang.Architecture.ServiceResident.Grant.Restart
