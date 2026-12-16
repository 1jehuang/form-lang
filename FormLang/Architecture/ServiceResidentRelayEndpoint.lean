import FormLang.Architecture.ServiceResidentRelayEnd
import FormLang.Architecture.ServiceResidentRelayProbe
import FormLang.Architecture.ServiceResidentRelayWipe

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- In the fixed 64-bit resident projection, a terminal schedule either shuts down
with erased memory or reaches the probe with its actual argument loads. -/
theorem endpoint {ram c plan x ie st d f n t q u rs} (boot : Startup.Run ram c plan x)
    (e : End ram x ie st d f n t) (r : execute x ie st d f q = some (u,rs))
    (done : Terminal u) :
    ((∃ ok, Done.Bus.output x u = some (0xf4,Scrub.codeFor ok)) ∧
      memory u = wipe resident (Nonce.Shared.traffic x q).1 ∧ Cleared (memory u)) ∨
    (∃ h b s j y v, u = .active v ∧ Submit.Opening ram x h b st d s j ∧
      Submit.Loaded ram x h b st d s j y v) := by
  have lim := completed boot e
  have time := (lim.first q).mp ⟨u,rs,r,done⟩
  have state : u = install (Nonce.Shared.traffic x q).1 t :=
    congrArg Prod.fst (Option.some.inj (r.symm.trans (lim.finish q time)))
  suffices (∃ ok, Done.Bus.output x t = some (0xf4,Scrub.codeFor ok)) ∨
      (∃ h b s j y v, u = .active v ∧ Submit.Opening ram x h b st d s j ∧
        Submit.Loaded ram x h b st d s j y v) by
    rcases this with ⟨ok,out⟩ | loaded
    · obtain ⟨_,a⟩ := cut boot r
      have actual : Done.Bus.output x u = some (0xf4,Scrub.codeFor ok) := by
        rw [state, Done.Bus.output_install, out]
      exact .inl ⟨⟨ok,actual⟩,a.cleared boot (by rw [actual]; simp)⟩
    · exact .inr loaded
  cases e with
  | probe a o load => exact .inr ⟨_,_,_,_,_,_,state,probe boot o a.text load q⟩
  | prior _ out => exact .inl ⟨_,out⟩
  | reject _ bad => exact .inl ⟨false,(bad.endAt f).out⟩

#print axioms endpoint

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
