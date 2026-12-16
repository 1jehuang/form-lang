import FormLang.Architecture.ServiceResidentRestart

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)
open Sys.KServiceRecovery (Job price)

/-- Paid jobs lost in restart gaps, regardless of the settlement flag. -/
def abandoned (p : Nat) (a : Snapshot) : List Part → List Job
  | [] => []
  | .boot v :: ps => abandoned p ((v.run a).getD a) ps
  | .gap g :: ps => (paid (g.action p a)).toList ++ abandoned p g.db ps

theorem debit {g : Lost} {p a z} (ok : g.run p a = some z) :
    let lost := (paid (g.action p a)).toList
    z = g.db ∧ lost.length + a.account.epoch = z.account.epoch ∧
      (lost.map fun j => Sys.KServiceRecovery.price j.q).sum + z.account.fuel = a.account.fuel := by
  have tr : Rate.Trace p a [g.action p a] z := .cons (Lost.step ok) (.nil z)
  have one : [g.action p a].filterMap paid = (paid (g.action p a)).toList := by
    cases g.action p a <;> rfl
  have len := congrArg List.length (tickets tr)
  rw [one, List.length_map, List.length_range'] at len
  refine ⟨((g.allowed p a z).mp ok).1, ?_, ?_⟩
  · rw [Nat.add_comm, len, tr.meter.2.1]
  · rw [← one]
    exact balance tr

theorem silent_sub (p : Nat) (a : Snapshot) (ps : List Part) :
    (omissions p a ps).Sublist (abandoned p a ps) := by
  induction ps generalizing a with
  | nil => exact .slnil
  | cons part ps ih =>
    cases part with
    | boot v => exact ih ((v.run a).getD a)
    | gap g =>
      rw [omissions, abandoned]
      refine List.Sublist.append ?_ (ih g.db)
      cases g.action p a with
      | reject | reopen => exact .slnil
      | paid j _ issued => cases issued <;> simp [silent, paid]

#print axioms debit
#print axioms silent_sub

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
