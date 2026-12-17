import FormLang.Architecture.ServiceResidentFenceRegion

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

variable {ram : BootByteWalk.Bytes} {x y : XSt} {k : Nat}

theorem invoked {dev decision response}
    (c : Issue.Service ram x dev decision response y k) : Outside x y := by
  cases c with
  | reject | cancel => exact Outside.refl x
  | invoke hand inv done =>
    intro u off
    unfold reserved at off
    by_cases lo : u < 0x100000
    · have stack := done.post.stack.lo
      refine Eq.trans (ServicePilotRestoreRaw.off _ _ (by unfold ServicePilotKeptMasked.Masked; omega)) ?_
      exact (done.post.frame u (by unfold ServiceResidentReset.Written; omega)).trans
        ((Reclaim.guest_low u (by omega) inv).trans (hand.below u (by omega)))
    · exact done.frame u (by omega) (Or.inr (by omega))

#print axioms invoked

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
