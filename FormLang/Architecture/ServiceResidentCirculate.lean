import FormLang.Architecture.ServiceResidentCirculateAll
import FormLang.Architecture.ServiceResidentCirculateBudget
import FormLang.Architecture.ServiceResidentCirculateCharges
import FormLang.Architecture.ServiceResidentCirculateClassify
import FormLang.Architecture.ServiceResidentCirculateComplete
import FormLang.Architecture.ServiceResidentCirculateExecute
import FormLang.Architecture.ServiceResidentCirculateExit
import FormLang.Architecture.ServiceResidentCirculateIsolate
import FormLang.Architecture.ServiceResidentCirculateMeter
import FormLang.Architecture.ServiceResidentCirculatePosition
import FormLang.Architecture.ServiceResidentCirculateUntouched
import FormLang.Architecture.ServiceResidentCirculateVolume

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
/-- Arbitrary tapes after an actual last publication, from the original
boot and dispatch witnesses. The new batch can stop inside the scheduler,
on a refused exchange, or at the next writer. The raw-tape condition is
for admission, not an assumption that all calls or ACKs succeed. -/
theorem atIndex {ram origin f h b bs t after book st l y v z rs xs tariff k d ops slots ns}
    {cpu plan ie irq q replies}
    (boot : Startup.Run ram cpu plan origin)
    (actual : Relay.execute origin ie st d irq q = some (.active v,replies))
    (pick : Submit.Picked h b y v)
    (result : Issue.Result ram origin f h b bs t after book st l y v z rs xs tariff k)
    (series : Permit.Series ram origin f h.nonce h.enabled st d l ops t.entries xs slots ns rs)
    {i : Nat} {e} (row : t.entries[i]? = some e) :
    ∃ x a pub bank fs p n endAt c gs tail, xs[i]? = some x ∧ slots[i]? = some a ∧
      ns[i]? = some n ∧ (Advance.upcoming rs)[i]? = some c ∧ t.entries.drop (i+1) = gs ++ tail ∧
      Notify.Row ram origin f h.nonce st d l ops x e c gs a pub bank fs p n endAt ∧
      Reclaim.Object x.m.mem ∧ Renew.Literal x.m.mem ∧ Permit.Has h.enabled x e ∧ Repeat.Within x e ∧
      (gs = [] → ∃ r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs p n endAt,
        ∀ (u w : Status) (irq : Mask.Supply), Behavior (h := h) r u w irq ∧
        ∀ m, (∃ s b j y v rows out, Issued (h := h) r u w irq m s b j y v rows out) ↔
          Permit.requested a w ≠ 0 ∧ Permit.requested a w &&& h.enabled = Permit.requested a w ∧
            ∃ n s lo hi b j, Notify.Cycle r u w n (.send s) ∧ Permit.Sample u w irq s lo hi ∧
              Submit.ReadyRows h (Permit.requested a w) u w hi (Echo.cursor a+19) j b ∧
              m = n+Mask.acceptedCost (lo-s.reads) (hi-lo)+Submit.price b hi j) := by
  obtain ⟨x,a,pub,bank,fs,p,n,endAt,c,gs,tail,hx,ha,hn,hc,more,r,lit,permit,credit⟩ :=
    Repeat.authorized result series row
  obtain ⟨x',hx',obj⟩ := Resume.original boot actual pick result row
  cases Option.some.inj (hx.symm.trans hx')
  refine ⟨x,a,pub,bank,fs,p,n,endAt,c,gs,tail,hx,ha,hn,hc,more,r,obj,lit,permit,credit,?_⟩
  rintro rfl
  exact ⟨r,fun u w irq => ⟨classify r obj lit permit credit u w irq,
    fun _ => offered r obj lit permit credit⟩⟩

#print axioms atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
