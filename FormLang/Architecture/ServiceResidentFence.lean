import FormLang.Architecture.ServiceResidentFenceCleared
import FormLang.Architecture.ServiceResidentFenceDelivery
import FormLang.Architecture.ServiceResidentFenceRelease

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {cpu origin x y z : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s t v w : S} {i j k l m n r nonce : Nat}
variable {f : Controller.Inputs} {bank : Bank} {e : Entry} {es : List Entry} {a : Report}
variable {rows : List Row} {out : End} {io : Channels} {first : Bool}
variable {xs : List Leg} {dst : Result} {p : Port} {u : Scrub.S}
open Hardware.ServiceDma (Request run)

/-- Every OUT in the continuation uses the actual stores on the returned
CPU's image. Appending checked requests cannot undo any erasure field.
The result covers success and refusal, not a quiet or stalled mask read. -/
theorem Contract.release {ok rs} (c : Contract ram origin)
    (actual : Relay.execute origin ie st d irq q = some (.active v,rs))
    (path : Bootstrap.Run ram origin ie st d irq q v h b s j t f rows out xs (.exit ok w u)) :
    let m := memory (.exit ok w u)
    Roundtrip.Erased ok w u ∧ m = wipe resident (bytes (machine w)) ∧
    Probes ram q rs m ∧ ∀ zs : List (Request reserved), Cleared (run zs m).1 := by
  have seen := (c.service actual path).2 .finish
  have done := released path
  exact ⟨done, final_image path, seen, clear_after seen done.2.1⟩

/-- One boot witness for admission, accounting, delivery and the exterior
frame. These are fixed 64-bit projection and checked-device theorems, not
physical DMA, compiler reachability or latency guarantees. -/
theorem execute (ram : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram cpu plan x ∧ Bootstrap.Contract ram x ∧
      (∀ ie st d irq, Responsive.ResponsiveInput st irq → Responsive.Progress ram x ie st d irq) ∧
      Conform.Checked ram x ∧ Fulfill.Approved ram x ∧ Contract ram x := by
  obtain ⟨x, boot, front, progress, checked, approved⟩ := Fulfill.execute ram cpu plan
  exact ⟨x, boot, front, progress, checked, approved, contract boot⟩

#print axioms Contract.release
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
