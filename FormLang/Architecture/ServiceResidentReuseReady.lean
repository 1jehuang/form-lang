import FormLang.Architecture.ServiceResidentOuter

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- Immediate readiness reaches STOP for a verified prefix in the fixed 64-bit
resident projection. This does not assert hardware or C reachability. -/
theorem ready {ram cpu plan x h m xs u n bs t}
    (boot : Startup.Run ram cpu plan x) (v : Verified h m xs u n bs t)
    (f : Controller.Inputs) (tail : Nat → UInt8) :
    let j := t.input.length + t.output.length
    let d := offered t.input tail
    let ops := Traffic.schedule h bs
    Raw.Receipt ram x f (fun _ => 0x21) d (bs.length + 1) j ops .stopped ∧
      Scheduled ram x f (fun _ => 0x21) d j ops .stopped h bs t u n := by
  have r := ready_receipt boot.armed v.run (Nat.lt_succ_self _) f tail
  have live := (Cleanup.confirm boot (Charge.statement r)).lift ServiceResidentBus.certify
  exact ⟨r, scheduled boot v r (reviewed v r live (offered_agrees _ _ _))⟩

#print axioms ready

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
