import FormLang.Architecture.ServiceResidentReusePath
import FormLang.Architecture.ServiceResidentReuseGap
import FormLang.Architecture.ServiceResidentReuseAccounts

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- In the fixed 64-bit projection, count both returned entries and paid restart gaps. -/
theorem Path.total {p env i a ram ps z m rs es} (r : Path p env i a ram ps z m rs es) :
    let lost := abandoned p a ps
    a.account.epoch + es.length + lost.length = z.account.epoch ∧
      (es.map Entry.charge).sum + (lost.map fun j => Sys.KServiceRecovery.price j.q).sum +
        z.account.fuel = a.account.fuel := by
  induction r with
  | nil => simp [abandoned]
  | boot first _ ih =>
    obtain ⟨epoch, fuel⟩ := first.balances
    simp only [abandoned, first.valid, Option.getD_some, List.length_append, List.map_append,
      List.sum_append]
    omega
  | gap ok _ ih =>
    obtain ⟨rfl, epoch, fuel⟩ := debit ok
    simp only [abandoned, List.length_append, List.map_append, List.sum_append]
    omega

#print axioms Path.total

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
