import FormLang.Architecture.ServiceResidentOuter
import FormLang.Architecture.ServiceResidentRestartDefs

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- The full verified entry projection accounts for every debit of the selected slot. -/
theorem balances {h m xs u n bs t i a} (v : Verified h m xs u n bs t)
    (found : m.lookup i = some a) :
    (owned i t.entries).length + a.account.epoch = (view n i).account.epoch ∧
    ((owned i t.entries).map Entry.charge).sum + (view n i).account.fuel = a.account.fuel := by
  obtain ⟨log, lane, paid, frames⟩ := v.paid i
  have rows := lane.matched v.run frames
  obtain ⟨fuel, epoch⟩ := exact_balance lane.steps paid.no_loss
  have initial : view m i = a := by simp [view, found]
  rw [initial] at fuel epoch
  rw [rows.length, Nat.add_comm, rows.rows.2.2.1]
  exact ⟨epoch, fuel⟩

#print axioms balances
end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
