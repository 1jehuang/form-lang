import FormLang.Architecture.ServiceResidentReusePath
import FormLang.Architecture.ServiceResidentReuseForecast

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- The same charged sequence used at completed handoffs, now viewed as
receive cuts for the existing projected-history theorems. -/
theorem Path.charged {p env i a ram ps z m rs es} (r : Path p env i a ram ps z m rs es) : Charged ps es := by
  induction r with
  | nil => exact .nil
  | boot first _ ih =>
    obtain ⟨_,received,rfl⟩ := first.received
    exact .boot received ih
  | gap _ _ ih => exact .gap _ ih

/-- At full completion the principal's entries do not depend on reboot
RAM, register inputs, guest plans, effective request lists or CPU interleaving. -/
theorem Path.unique {p env i a ram ps z m rs es} (r : Path p env i a ram ps z m rs es)
    {p' env' i' a' ram' z' m' rs' es'} (s : Path p' env' i' a' ram' ps z' m' rs' es') : es = es' := by
  induction r generalizing i' a' ram' rs' es' with
  | nil => cases s; rfl
  | boot first _ ih =>
    cases s with
    | boot second rest => rw [(first.unique second).2.2,ih rest]
  | gap _ _ ih => cases s with | gap _ rest => exact ih rest

#print axioms Path.charged
#print axioms Path.unique

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
