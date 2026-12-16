import FormLang.Architecture.ServiceResidentEnrollContinue
import FormLang.Architecture.ServiceResidentEnrollDrain
import FormLang.Architecture.ServiceResidentScrubFinish
import FormLang.Architecture.ServiceResidentBus
import FormLang.Architecture.ServiceResidentExit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResident ServiceResidentWipe.Scrub

/-- In the fixed 64-bit resident projection, link the prepared session's final
poll and RET to cleanup on the actual returned state. -/
theorem Prepared.closed {ram x h v input output bs es u f rs y k st j} (a : Prepared ram x h v)
    (wire : Session input output h bs es u)
    (r : Controller.Drained ram f h h.start (machine v) bs rs es u y k)
    (w : Traffic.Walk st 0 (Traffic.schedule h bs) j true (Traffic.schedule h bs)) :
    Controller.CleanStage y ∧ Cleanup.Chain ram f h.nonce es y ∧
    Shutdown x y (Traffic.schedule h bs) st j ∧
    ServiceResidentBus.Certified (Return.afterRet (returnState y (st (j-1)))) 0x1003da true 20524 := by
  obtain ⟨clean, chain⟩ := finished r.steps a.safe.2 a.safe.1
  obtain ⟨_,supply⟩ := Traffic.success_iff.mp w
  have shut := (shutdown_of_drain wire r a.saved (Nat.le_refl _) supply).2
  refine ⟨clean, chain, shut, ServiceResidentBus.certify
    ⟨ret_link (clean := true) ?_ shut.ret.eax, (same_pages Return.wipeCode).mp shut.ready⟩⟩
  rw [shut.ret.same]
  exact chain.text

#print axioms Prepared.closed

theorem Installed.closed {ram x h v input output bs es u f rs y k st j} (a : Installed ram x h v)
    (wire : Session input output h bs es u)
    (r : Controller.Drained ram f h h.start (machine v) bs rs es u y k)
    (w : Traffic.Walk st 0 (Traffic.schedule h bs) j true (Traffic.schedule h bs)) :
    Controller.CleanStage y ∧ Cleanup.Chain ram f h.nonce es y ∧
    Shutdown x y (Traffic.schedule h bs) st j ∧
    ServiceResidentBus.Certified (Return.afterRet (returnState y (st (j-1)))) 0x1003da true 20524 :=
  a.prepared.closed wire r w

#print axioms Installed.closed
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll