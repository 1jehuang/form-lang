import FormLang.Architecture.ServiceResidentReuseVisit
import FormLang.Architecture.ServiceResidentReuseRows

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- Epoch and fuel changes count exactly the entries owned by this slot. -/
theorem One.balances {w ram b a z m rs es} (o : One w ram b a z m rs es) :
    es.length + a.account.epoch = z.account.epoch ∧
    (es.map Entry.charge).sum + z.account.fuel = a.account.fuel := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, found, _, verified, rfl, rfl, _⟩ := o
  exact Reuse.balances verified found

/-- Read the same recovered slot at enrollment and return in the projected run. -/
theorem One.accounts {w ram b a z m rs es} (o : One w ram b a z m rs es) :
    ∃ h bs t u n x s y, Run w ram h bs t u n x s y m rs ∧ es = owned b.slot t.entries ∧
      b.slot < 16 ∧ Admission.account Admission.bankLayout (Enroll.machine s) b.slot = a.account ∧
      Admission.account Admission.bankLayout (state y) b.slot = z.account := by
  obtain ⟨h, _, bs, t, u, n, x, s, y, start, found, _, _, rfl, entries, run⟩ := o
  obtain ⟨bound, _, bankEq⟩ := recovered start found
  obtain ⟨_, _, _, _, _, served, _, _⟩ := run.body
  exact ⟨h, bs, t, u, n, x, s, y, run, entries, bound,
    (served.live.ready.held b.slot bound).trans bankEq, served.done.rows b.slot bound⟩

#print axioms One.balances
#print axioms One.accounts

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
