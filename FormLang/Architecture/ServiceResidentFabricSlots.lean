import FormLang.Architecture.ServiceResidentFabricDefs
import FormLang.Architecture.ServiceResidentSharedEvent

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

-- Setup exposes exactly the word memory used by the enrollment overlay.
private def project (s : S) : Nonce.State → S
  | .prior (.setup p) => {s with base := {s.base with m := {s.base.m with mem := p.mem}}}
  | _ => s

theorem twice (m n : Bytes) (v : State) : install m (install n v) = install m v := by
  have h (s : S) : overlay m (overlay n s) = overlay m s :=
    congrArg (project s) (Nonce.Shared.twice m n (.prior (.setup (Prime.start s.base))))
  cases v <;> simp only [install, Nonce.Shared.twice, h]

theorem absorb (c n : Bytes) (v : State) : install (blend c n) v = install n v := by
  have h (s : S) : overlay (blend c n) s = overlay n s :=
    congrArg (project s) (Nonce.Shared.absorb c n (.prior (.setup (Prime.start s.base))))
  cases v <;> simp only [install, Nonce.Shared.absorb, h]

#print axioms twice
#print axioms absorb
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
