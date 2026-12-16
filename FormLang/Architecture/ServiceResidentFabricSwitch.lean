import FormLang.Architecture.ServiceResidentFabricDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

theorem enter_install (m : Bytes) (v : Nonce.State) :
    enter (Nonce.Shared.install m v) = install m (enter v) := by
  cases v with
  | intake p s =>
    have pc : (Nonce.Shared.input m s).pc = s.pc := rfl
    simp only [Nonce.Shared.install, enter, pc]
    split <;> rfl
  | _ => rfl

theorem hand_install (m : Bytes) (ie : Bool) (v : S) :
    hand ie (overlay m v) = install m (hand ie v) := by
  have pc : (overlay m v).pc = v.pc := rfl
  simp only [hand, pc]
  split <;> rfl

theorem machine_install (m : Bytes) (v : S) :
    machine (overlay m v) = backing m (machine v) := by
  rfl

#print axioms enter_install
#print axioms hand_install
#print axioms machine_install

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
