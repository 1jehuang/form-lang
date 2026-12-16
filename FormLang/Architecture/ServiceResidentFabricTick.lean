import FormLang.Architecture.ServiceResidentFabricSwitch
import FormLang.Architecture.ServiceResidentFabricAct
import FormLang.Architecture.ServiceResidentFabricPhase
import FormLang.Architecture.ServiceResidentSharedStep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

theorem tick {ram cpu plan x ie st d v} (boot : Startup.Run ram cpu plan x)
    (a : Reached x ie st d v) (m : Bytes) :
    stepAt x ie st d (install m v) = (stepAt x ie st d v).map (install m) := by
  cases a with
  | @prior n v p h =>
    simp only [install,stepAt,Nonce.Shared.tick boot h]
    cases Nonce.stepAt x ie st d v <;> simp only [Option.map_none,Option.map_some,enter_install]
  | @header s back f p =>
    simp only [install,stepAt,step_eq (p.access back)]
    cases step st d s <;> simp only [Option.map_none,Option.map_some,hand_install]
  | @refusal s w f a =>
    have eq := Nonce.Shared.wipe_step a (m := ServicePilotLiveDecode.bytes (machine (overlay m s)))
      (Nonce.Shared.stable_image m s.base.m.mem)
    simp only [install,stepAt,eq,Option.map_map]
    rfl

#print axioms tick

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
