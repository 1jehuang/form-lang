import FormLang.Architecture.ServiceResidentFenceCut
import FormLang.Architecture.ServiceResidentFenceDeviceRun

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

/-- Through the CALL or early exit traffic is interleaved. At later
service cuts test the current byte image with an arbitrary new burst.
The latter statement does not yet execute another CPU instruction on
the result of this burst. -/
structure Contract (ram : BootByteWalk.Bytes) (origin : XSt) : Prop where
  relay : ∀ {ie st d irq q w rs}, Relay.execute origin ie st d irq q = some (w,rs) →
    Probes ram q rs (Done.Bus.memory w)
  service : ∀ {ie st d irq q v h b s j t f rows out xs dst rs},
    Relay.execute origin ie st d irq q = some (.active v,rs) →
    Bootstrap.Run ram origin ie st d irq q v h b s j t f rows out xs dst →
    Along ram origin h f st d irq (machine v) rows out xs dst ∧
    ∀ {mem}, Cut ram origin ie st d irq h f v t rows out xs dst mem → Probes ram q rs mem

theorem contract (boot : Startup.Run ram cpu plan origin) : Contract ram origin := by
  refine ⟨fun run => observed boot run, ?_⟩
  intro ie st d irq q v h b s j t f rows out xs dst rs actual path
  refine ⟨along path, fun point => ?_⟩
  have start : Probes ram q rs (bytes (machine v)) := observed boot actual
  exact start.also (frame path point)

#print axioms Contract
#print axioms contract

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
