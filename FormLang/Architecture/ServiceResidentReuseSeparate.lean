import FormLang.Architecture.ServiceResidentReuseOutside
import FormLang.Architecture.ServiceResidentReuseCharges
import FormLang.Architecture.ServiceResidentReuseAppend
import FormLang.Architecture.ServiceResidentOuterPair

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- Equal ordered requests preserve exterior agreement and give equal replies. -/
theorem Path.separate {p env i a ram ps z m rs es} (r : Path p env i a ram ps z m rs es)
    {p2 env2 i2 a2 ram2 ps2 z2 m2 rs2 es2} (s : Path p2 env2 i2 a2 ram2 ps2 z2 m2 rs2 es2)
    (same : Hardware.ServiceDma.AgreeOutside ServiceResidentDma.reserved ram ram2)
    (order : ServiceResidentDma.requests (history env i ps) =
      ServiceResidentDma.requests (history env2 i2 ps2)) :
    Hardware.ServiceDma.AgreeOutside ServiceResidentDma.reserved m m2 ∧ rs = rs2 :=
  r.devices.separate s.devices same order

/-- For shared parts, only actions at the consumed indices need to agree. -/
theorem Path.matches {p env i a ram ps z m rs es} (r : Path p env i a ram ps z m rs es)
    {p2 env2 a2 ram2 z2 m2 rs2 es2} (s : Path p2 env2 i a2 ram2 ps z2 m2 rs2 es2)
    (same : Hardware.ServiceDma.AgreeOutside ServiceResidentDma.reserved ram ram2)
    (actions : ∀ j, i ≤ j → j < i + count ps → (env j).actions = (env2 j).actions) :
    Hardware.ServiceDma.AgreeOutside ServiceResidentDma.reserved m m2 ∧ rs = rs2 ∧ es = es2 := by
  obtain ⟨mem, replies⟩ := r.separate s same
    (congrArg ServiceResidentDma.requests (fixed i ps actions))
  exact ⟨mem, replies, r.unique s⟩

#print axioms Path.separate
#print axioms Path.matches

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
