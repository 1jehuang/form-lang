import FormLang.Architecture.ServiceResidentEnrollContinue
import FormLang.Architecture.ServiceResidentEnrollDrain
import FormLang.Architecture.ServiceResidentScrubFinish
import FormLang.Architecture.ServiceResidentBus
import FormLang.Architecture.ServiceResidentExit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResident ServiceResidentWipe.Scrub

/-- In the fixed 64-bit resident projection, link the installed session's final
poll and RET to cleanup on the actual returned state. -/
theorem Installed.closed {ram x h v input output bs es u f rs y k} (a : Installed ram x h v)
    (wire : Session input output h bs es u)
    (r : Controller.Drained ram f h h.start (machine v) bs rs es u y k) :
    Controller.CleanStage y ∧ Cleanup.Chain ram f h.nonce es y ∧
    Shutdown x y (Traffic.schedule h bs) (fun _ => 0x21) (input.length + output.length) ∧
    ServiceResidentBus.Certified (Return.afterRet (returnState y 0x21)) 0x1003da true 20524 := by
  obtain ⟨clean, chain⟩ := finished r.steps a.safe.2 a.safe.1
  have shut := immediate_of_drain wire r a.saved
  refine ⟨clean, chain, shut, ServiceResidentBus.certify
    ⟨ret_link (clean := true) ?_ shut.ret.eax, (same_pages Return.wipeCode).mp shut.ready⟩⟩
  rw [shut.ret.same]
  exact chain.text

#print axioms Installed.closed
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
