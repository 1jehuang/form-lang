import FormLang.Architecture.ServiceResidentFabricInstall

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

open ServicePilotLiveDecode (bytes)

/-- The observed length fixes the branch without assuming that an arbitrary
caller has cleared EAX. Both executions start on the original registers. -/
private theorem rejected {w : XSt} (a : ServiceResidentBus.Certified w 0x1003da false 20523) :
    Scrub.accepted w.r = false := by
  have actual := Scrub.unified Return.wipeCode a.text w.r w.zf w.df false
  have path := actual.done
  cases e : Scrub.accepted w.r with
  | false => rfl
  | true =>
    rw [e, (a.steps false).past _ (by decide)] at path
    contradiction

/-- Keep the actual return registers and use the ready, possibly marked
page-table image. Neither readiness nor the branch is assumed of the result. -/
theorem certified {w : XSt} {m : Bytes} (a : ServiceResidentBus.Certified w 0x1003da false 20523)
    (ok : ServiceResidentPages.Ready resident m) : ServiceResidentBus.Certified (backing m w) 0x1003da false 20523 := by
  have text : Scrub.Text (bytes (backing m w)) :=
    ServiceResidentBus.text a.text (Nonce.Shared.stable_image m w.m.mem)
  have steps := Scrub.unified Return.wipeCode text w.r w.zf w.df
  rw [rejected a] at steps
  exact ServiceResidentBus.certify ⟨⟨text,steps,a.scan,a.length⟩,Controller.table_ready (tables ok w)⟩

#print axioms certified

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
