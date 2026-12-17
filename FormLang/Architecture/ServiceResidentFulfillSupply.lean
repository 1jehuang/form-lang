import FormLang.Architecture.ServiceResidentConform

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)
/-- A wake is needed only at an actual missed idle sample on the
specified transfer schedule. No post-session supply is required. -/
def Wakes (st : Status) (irq : Mask.Supply) (i : Nat) (ops : List Op) : Prop :=
  ∀ {pre byte post k l}, ops = pre ++ .idle byte :: post →
    Walk st i pre k true pre → Poll st k (.idle byte) l true → Mask.Enough irq k (l-k-1)

/-- Successful device samples and data, not an execution hypothesis. -/
structure Supply (st d : Status) (irq : Mask.Supply) (i r : Nat) (ops : List Op) (j : Nat) : Prop where
  poll : Walk st i ops j true ops
  data : Follows d r ops
  wake : Wakes st irq i ops

#print axioms Wakes
#print axioms Supply

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
