import FormLang.Architecture.ServiceResidentSubmitSweep
import FormLang.Architecture.ServiceResidentEnrollClose

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServiceResident ServiceResidentWipe.Scrub

/-- Close the active sweep and remaining rounds at the actual final poll and RET
in the fixed 64-bit resident projection, without repeating the first intake. -/
theorem Completion.closed {ram f h y b bs es u z k x input output st j}
    (a : Completion ram f h y b bs es u z k) (saved : Prologue.Saved x y)
    (clean : Controller.CleanStage y)
    (txt : ServiceResidentWipe.Scrub.Text (ServicePilotLiveDecode.bytes y))
    (wire : Session input output h (b::bs) es u)
    (w : Traffic.Walk st 0 (Traffic.schedule h (b::bs)) j true (Traffic.schedule h (b::bs))) :
    Controller.CleanStage z ∧ Cleanup.Chain ram f h.nonce es z ∧
    Shutdown x z (Traffic.schedule h (b::bs)) st j ∧
    ServiceResidentBus.Certified (Return.afterRet (returnState z (st (j-1)))) 0x1003da true 20524 := by
  obtain ⟨_,_,_,_,_,_,_,entries,_,first,rest⟩ := a.path
  have front := Cleanup.sweep first.steps txt
  obtain ⟨done,tail⟩ := Enroll.finished rest.steps (clean_sweep first.steps clean) front.text
  have kept := loop_saved rest.steps (sweep_saved first.steps saved)
  obtain ⟨_,supply⟩ := Traffic.success_iff.mp w
  have shut := (shutdown_of_live wire a.live a.terminal kept (Nat.le_refl _) supply).2
  refine ⟨done, ⟨tail.text, ?_⟩, shut, ServiceResidentBus.certify
    ⟨ret_link (clean := true) ?_ shut.ret.eax, (same_pages Return.wipeCode).mp shut.ready⟩⟩
  · rw [entries]
    exact List.forall_mem_append.mpr ⟨front.issued, tail.issued⟩
  · rw [shut.ret.same]
    exact tail.text

#print axioms Completion.closed
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
