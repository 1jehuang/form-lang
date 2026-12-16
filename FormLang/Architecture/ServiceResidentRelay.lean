import FormLang.Architecture.ServiceResidentDecline
import FormLang.Architecture.ServiceResidentRelayContract
import FormLang.Architecture.ServiceResidentRelayDelivery
import FormLang.Architecture.ServiceResidentRelayStopped

/-! One CPU/device schedule from CALL through the first accepted batch,
STOP, or a refusal. Only the independently reviewed stream carries authority.
The remaining controller body still uses the projected sweep contract. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Backend.X64 Sys.KResident Sys.KResident.Review ServiceResidentWitnessElf

/-- Attach unsplit execution to the same stopped receipt, without requesting
another header, resetting the device map, or re-running packet intake. -/
def ContinuousRun (mem : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {inputs st d j ops h bs t u n}, Submitted mem x inputs st d j ops .stopped h bs t u n →
    match bs with
    | [] => ∃ p lo hi, Relay.Stopped mem x inputs st d j h t u n p lo hi
    | b::rest => ∃ p lo hi, Relay.Delivery mem x inputs st d j h b rest t u n p lo hi

theorem continuous_run {mem cpu plan x} (boot : Startup.Run mem cpu plan x) : ContinuousRun mem x := by
  intro inputs st d j ops h bs t u n a
  cases bs with
  | nil =>
    obtain ⟨p,lo,hi,stop⟩ := a.empty rfl rfl
    exact ⟨p,lo,hi,Relay.stopped boot stop⟩
  | cons b rest =>
    obtain ⟨p,lo,hi,path⟩ := a.packets rfl b rest rfl
    exact ⟨p,lo,hi,Relay.delivery boot path⟩

theorem execute_continuous (mem : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem cpu plan x ∧ Nonce.Shared.Contract mem x ∧
      Enroll.Fabric.Contract mem x ∧ Done.Bus.Contract mem x ∧
      (∀ f st d limit, 16*limit < 2^64 → ∃ j ops tag,
        Raw.Receipt mem x f st d limit j ops tag ∧ Done.Linked mem x st d j ops tag) ∧
      SubmittedStream mem x ∧ Submit.Contract mem x ∧
      Relay.Contract mem x ∧ ContinuousRun mem x := by
  obtain ⟨x,boot,bus,header,device,raw,stream,receive⟩ := execute_received mem cpu plan
  exact ⟨x,boot,bus,header,device,raw,stream,receive,Relay.contract boot,continuous_run boot⟩

#print axioms ContinuousRun
#print axioms continuous_run
#print axioms execute_continuous
end FormLang.Architecture.ServiceResident.Grant
