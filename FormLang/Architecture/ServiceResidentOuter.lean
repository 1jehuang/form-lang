import FormLang.Architecture.ServiceResidentOuterReceipt
import FormLang.Architecture.ServiceResidentOuterWindows
import FormLang.Architecture.ServiceResidentFabric

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

open ServicePilotWirePoll (Status)
open ServiceResidentBus (Pulse events ticks)
open Hardware.ServiceDma (Reply)
open Sys.KResident (Header Batch)
open Sys.KResident.Review (Book)
open Sys.KReady.Progress (Round)
open ServiceResident (returnState)

/-- All paid timer alternatives inherit exactly the device history preceding
this session's first batch. Confirmation does not require a second debit. -/
theorem Served.timed {ram x f st j h bs t u n q s out rs y k}
    (p : Served ram x f st j h bs t u n q s out rs y k) :
    ∀ e ∈ t.entries, ServiceResident.Cleanup.TimedFor (Post ram (events q) out) ram f h.nonce e :=
  fun e he => (p.calls.atCall _ he).timed p.entered

/-- In STOP receipts both the clock and the verified stream are fixed
before the external pulse history is supplied. -/
def Stopped (ram : Bytes) (x : XSt) (f : Controller.Inputs) (st d : Status) (j : Nat)
    (h : Header) (bs : List Batch) (t : Sys.KResident.Stream.Trace) (u : Sys.KResident.State)
    (n : Book) : Prop :=
  ∃ v, Enroll.Fabric.Paid ram x f st d j h bs t u n v ∧
    ∀ ie q, ticks q = Enroll.price v.reads h →
      ∃ s out rs y k, Enroll.Fabric.execute x ie st d q = some (.header s,out) ∧
        Served ram x f st j h bs t u n q s out rs y k

theorem stopped {ram x f st d j ops tag h bs t u n} (contract : Enroll.Fabric.Contract ram x)
    (a : ServiceResident.Grant.Scheduled ram x f st d j ops tag h bs t u n)
    (endAt : tag = .stopped) : Stopped ram x f st d j h bs t u n := by
  obtain ⟨v,paid,_⟩ := a.mixed endAt
  exact ⟨v,paid,windows contract paid⟩

/-- Same boot for every input, receipt and checked offer. Mixed startup
and terminal histories are related by the projected loop, not by a reset.
Nothing here models external transfers within that loop or physical DMA. -/
structure Contract (ram : Bytes) (x : XSt) : Prop where
  raw : ∀ {f st d limit j ops tag}, ServiceResident.Raw.Receipt ram x f st d limit j ops tag →
    Receipt ram x f st j ops tag
  cut : ∀ {ie st d q u rs}, Enroll.Fabric.execute x ie st d q = some (u,rs) →
    Trace ram (events q) (Enroll.Fabric.memory u) rs
  paid : ∀ {f st d j ops tag h bs t u n},
    ServiceResident.Grant.Scheduled ram x f st d j ops tag h bs t u n → tag = .stopped →
      Stopped ram x f st d j h bs t u n

theorem contract {ram cpu plan x} (boot : Startup.Run ram cpu plan x)
    (fabric : Enroll.Fabric.Contract ram x) : Contract ram x :=
  ⟨receipt boot,atPrefix fabric,stopped fabric⟩

theorem execute (ram : Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram cpu plan x ∧ Nonce.Shared.Contract ram x ∧
      Enroll.Fabric.Contract ram x ∧ Contract ram x ∧ ServiceResident.Grant.ScheduledStream ram x := by
  obtain ⟨x,boot,bus,fabric,stream⟩ := ServiceResident.Grant.execute_fabric ram cpu plan
  exact ⟨x,boot,bus,fabric,contract boot fabric,stream⟩

#print axioms Served.timed
#print axioms stopped
#print axioms contract
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
