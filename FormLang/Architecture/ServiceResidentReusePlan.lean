import FormLang.Architecture.ServiceResidentOuter
import FormLang.Architecture.ServiceResidentRestart

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- Pulses may be interspersed arbitrarily. Choosing a schedule before
seeing the startup count fixes its external events, not their placement. -/
structure Plan where
  cpu : XSt
  setup : ServicePilotProbeBoot.Plan
  inputs : Controller.Inputs
  tail : Nat → UInt8
  enter : Bool
  leave : Bool
  front : Nat → List Pulse
  prior : List Event
  clock : ∀ n, ticks (front n) = n
  order : ∀ n, events (front n) = prior
  back : List Pulse
  cost : ticks back = 20524

def Plan.actions (w : Plan) := w.prior ++ events w.back

/-- Unsubmitted reservations do not consume a boot index, cause a device
request or reset any byte. -/
def history (env : Nat → Plan) : Nat → List Part → List Event
  | _, [] => []
  | i, .boot _ :: ps => (env i).actions ++ history env (i+1) ps
  | i, .gap _ :: ps => history env i ps

def count : List Part → Nat
  | [] => 0
  | .boot _ :: ps => count ps + 1
  | .gap _ :: ps => count ps

#print axioms history
#print axioms count

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
