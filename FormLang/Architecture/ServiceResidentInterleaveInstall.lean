import FormLang.Architecture.ServiceResidentInterleaveDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

theorem twice (m n : Bytes) (v : State) : install m (install n v) = install m v := by
  have h (s : S) : overlay m (overlay n s) = overlay m s :=
    Enroll.State.header.inj (Enroll.Fabric.twice m n (.header s))
  cases v <;> simp only [install, Enroll.Fabric.twice, h]

theorem absorb (c n : Bytes) (v : State) : install (blend c n) v = install n v := by
  have h (s : S) : overlay (blend c n) s = overlay n s :=
    Enroll.State.header.inj (Enroll.Fabric.absorb c n (.header s))
  cases v <;> simp only [install, Enroll.Fabric.absorb, h]

theorem arrive_install (m : Bytes) (v : Enroll.State) :
    arrive (Enroll.Fabric.install m v) = install m (arrive v) := by
  cases v with
  | header s =>
    have pc : (overlay m s).pc = s.pc := rfl
    simp only [Enroll.Fabric.install, arrive, pc]
    split <;> rfl
  | _ => rfl

theorem hand_install (m : Bytes) (ie : Bool) (s : S) :
    hand ie (overlay m s) = install m (hand ie s) := by
  have pc : (overlay m s).pc = s.pc := rfl
  simp only [hand, pc]
  split <;> rfl

theorem terminal (m : Bytes) (v : State) : Terminal (install m v) ↔ Terminal v := by
  cases v with
  | before u => exact (Enroll.Fabric.effect m u).1
  | _ => rfl

#print axioms twice
#print axioms absorb
#print axioms arrive_install
#print axioms hand_install
#print axioms terminal

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
