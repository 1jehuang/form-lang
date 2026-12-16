import FormLang.Architecture.ServiceResidentSubmit
import FormLang.Architecture.ServiceResidentDeclineContract

/-! Combine the existing checked offer with arbitrary mixed first-packet
reception on the same projected machine. Neither an allowed owner mask nor
a well-formed packet is evidence of a host grant. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Backend.X64 Sys.KResident ServiceResidentWitnessElf

theorem execute_received (mem : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem cpu plan x ∧ Nonce.Shared.Contract mem x ∧
      Enroll.Fabric.Contract mem x ∧ Done.Bus.Contract mem x ∧
      (∀ f st d limit, 16*limit < 2^64 → ∃ j ops tag,
        Raw.Receipt mem x f st d limit j ops tag ∧ Done.Linked mem x st d j ops tag) ∧
      SubmittedStream mem x ∧ Submit.Contract mem x := by
  obtain ⟨x,boot,bus,header,device,raw,stream⟩ := execute_submitted mem cpu plan
  exact ⟨x,boot,bus,header,device,raw,stream,Submit.contract boot⟩

#print axioms execute_received
end FormLang.Architecture.ServiceResident.Grant
