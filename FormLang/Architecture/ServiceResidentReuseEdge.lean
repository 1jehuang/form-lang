import FormLang.Architecture.ServiceResidentReuseBreak
import FormLang.Architecture.ServiceResidentReuseOutside

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- Isolate a chosen boot, retaining both RAM boundaries and both chronological logs. -/
theorem Path.edge {p env i a ram ps v qs z m rs es}
    (r : Path p env i a ram (ps ++ .boot v :: qs) z m rs es) :
    ∃ b c mid after us vs ws fs gs ks, Path p env i a ram ps b mid us fs ∧
      One (env (i + count ps)) mid v b c after vs gs ∧
      Path p env (i + count ps + 1) c after qs z m ws ks ∧
      rs = us ++ (vs ++ ws) ∧ es = fs ++ (gs ++ ks) ∧
      (0 < count ps → ServiceResidentWipe.Cleared mid) ∧ ServiceResidentWipe.Cleared after := by
  obtain ⟨b, mid, us, _, fs, _, left, right, rfl, rfl⟩ := r.split
  cases right with
  | boot first later =>
    exact ⟨b, _, mid, _, us, _, _, fs, _, _, left, first, later, rfl, rfl,
      left.clearing.2, first.output.1⟩

#print axioms Path.edge

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
