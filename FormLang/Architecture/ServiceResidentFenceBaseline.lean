import FormLang.Architecture.ServiceResidentFenceDevice
import FormLang.Architecture.ServiceResidentFenceLaunch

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
open Hardware.ServiceDma (Request Reply run)

/-- Strip CPU clocks and page operations, retaining the exact order of
checked requests. The reference device starts in the incoming RAM, not in
an ELF or service snapshot. -/
abbrev requests (q : List Pulse) := ServiceResidentDma.requests (ServiceResidentBus.events q)

def baseline (ram : BootByteWalk.Bytes) (q : List Pulse) := run (requests q) ram

theorem initial {rs u} (boot : Startup.Run ram cpu plan origin)
    (actual : Relay.execute origin ie st d irq q = some (u,rs)) :
    Alike (baseline ram q).1 (Done.Bus.memory u) ∧ rs = (baseline ram q).2 := by
  obtain ⟨_, cut⟩ := Relay.cut boot actual
  exact ⟨cut.state.separate.outside, cut.state.separate.replies⟩

/-- The same observation can also be made relative to the live bus
image, whose private bytes need not agree with incoming RAM. -/
theorem align {rs} (boot : Startup.Run ram cpu plan origin)
    (actual : Relay.execute origin ie st d irq q = some (.active s,rs)) :
    Alike (baseline ram q).1 (Nonce.Shared.traffic origin q).1 := by
  have a : Alike (baseline ram q).1 (bytes (machine s)) := (initial boot actual).1
  have b := (launched boot actual).1
  exact fun p off => (b p off).symm.trans (a p off)

#print axioms initial
#print axioms align

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
