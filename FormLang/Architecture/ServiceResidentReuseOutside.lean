import FormLang.Architecture.ServiceResidentReusePath

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- Compose the exterior RAM and device observations across resident boots. -/
theorem Path.devices {p env i a ram ps z m rs es} (r : Path p env i a ram ps z m rs es) :
    Outer.Trace ram (history env i ps) m rs := by
  induction r with
  | nil => exact ⟨fun _ _ => rfl, rfl⟩
  | boot first _ ih => exact first.output.2.join ih
  | gap _ _ ih => exact ih

/-- Recovery alone preserves arbitrary RAM. Otherwise the last boot clears it
at the resident wipe locations, and subsequent gaps preserve that result. -/
theorem Path.clearing {p env i a ram ps z m rs es} (r : Path p env i a ram ps z m rs es) :
    (count ps = 0 → m = ram ∧ rs = [] ∧ es = []) ∧
    (0 < count ps → ServiceResidentWipe.Cleared m) := by
  induction r with
  | nil => exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => False.elim (Nat.lt_irrefl 0 h)⟩
  | gap _ _ ih => exact ih
  | @boot _ _ _ _ _ _ ps _ _ _ _ _ _ first _ ih =>
    refine ⟨fun h => False.elim (Nat.succ_ne_zero _ h), fun _ => ?_⟩
    rcases Nat.eq_zero_or_pos (count ps) with h | h
    · rw [(ih.1 h).1]
      exact first.output.1
    · exact ih.2 h

#print axioms Path.devices
#print axioms Path.clearing

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
