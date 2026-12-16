import FormLang.Architecture.ServiceResidentRelayFactor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- Normalize the first probe endpoints in the fixed 64-bit resident projection.
This does not replay device traffic before the argument loads. -/
theorem probe {ram c plan x h st d s b j y v} (boot : Startup.Run ram c plan x)
    (o : Submit.Opening ram x h b st d s j) (text : Submit.Text s.base.m.mem)
    (a : Submit.Loaded ram x h b st d s j y v) (q : List Pulse) :
    let m := (Nonce.Shared.traffic x q).1
    Submit.Opening ram x h b st d (overlay m s) j ∧
      Submit.Loaded ram x h b st d (overlay m s) j (overlay m y) (overlay m v) := by
  let m := (Nonce.Shared.traffic x q).1
  have moved := o.move (Enroll.Fabric.traffic_ready boot q)
  obtain ⟨y', v', other⟩ := moved.load (text.overlay (s := s) m)
  obtain ⟨rfl, rfl⟩ := a.overlay other
  exact ⟨moved, other⟩

#print axioms probe

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
