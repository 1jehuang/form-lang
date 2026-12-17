import FormLang.Architecture.ServiceResidentReclaimRun
import FormLang.Architecture.ServiceResidentReclaimText
import FormLang.Architecture.ServiceResidentMaskReturn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem mask_text {m} (code : Code m) : Mask.Text m := by
  constructor
  all_goals
    rw [code _ _ (by decide) (by decide), residentView.extract]
    decide +kernel

theorem jump {x : XSt} (code : Code x.m.mem) :
    Reclaim.Trail 2 ⟨0x11e77c,x⟩ ⟨0x11e450,x.set 1 (x.r 14 % 2^32)⟩ := by
  have t := Reclaim.attached code
  have mov := Reclaim.fire (x := x) (Reclaim.at_11e77c t) (by decide) trivial
  have stop := Reclaim.fire (x := x.set 1 (x.r 14 % 2^32)) (Reclaim.at_11e77f t) (by decide) trivial
  have endPC : 0x11e77f + 5 - 0x334 = 0x11e450 := by decide
  change Reclaim.Trail 1 _ ⟨0x11e77f + 5 - 0x334,x.set 1 (x.r 14 % 2^32)⟩ at stop
  rw [endPC] at stop
  exact mov.join stop

#print axioms mask_text
#print axioms jump
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
