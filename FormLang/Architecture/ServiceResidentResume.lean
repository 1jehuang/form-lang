import FormLang.Architecture.ServiceResidentResumeAccount
import FormLang.Architecture.ServiceResidentResumeBank
import FormLang.Architecture.ServiceResidentResumeBudget
import FormLang.Architecture.ServiceResidentResumeEarly
import FormLang.Architecture.ServiceResidentResumeOutcome
import FormLang.Architecture.ServiceResidentResumePrefix
import FormLang.Architecture.ServiceResidentResumeProvenance
import FormLang.Architecture.ServiceResidentResumeTiming
import FormLang.Architecture.ServiceResidentResumeWaiting

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
/-- From the *original* boot, relay and dispatch witnesses. Each occurrence
at a round boundary supports the entire retry behavior on arbitrary input,
with the exact criterion for another response attempt. No second initial
object, ledger, guest run, ACK or sufficient whole-batch space is assumed.
See Delivery.execute, Delivery.outcome and prefix_run for the actual cuts. -/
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
        ∀ m, (∃ v o rep billIO last, Delivery (h := h) r u w irq m v o rep billIO last) ↔
          e.number < 2^64-1 ∧ Permit.requested a w ≠ 0 ∧ Permit.requested a w &&& h.enabled = Permit.requested a w ∧
            ∃ n s lo hi b j, Notify.Cycle r u w n (.send s) ∧ Permit.Sample u w irq s lo hi ∧
              Submit.ReadyRows h (Permit.requested a w) u w hi (Echo.cursor a+19) j b ∧
              m = n+Mask.acceptedCost (lo-s.reads) (hi-lo)+Submit.price b hi j) := by
  obtain ⟨x,a,pub,bank,fs,p,n,endAt,c,gs,tail,hx,ha,hn,hc,more,r,lit,permit,credit⟩ :=
    Repeat.authorized result series row
  obtain ⟨x',hx',obj⟩ := original boot actual pick result row
  cases Option.some.inj (hx.symm.trans hx')
  refine ⟨x,a,pub,bank,fs,p,n,endAt,c,gs,tail,hx,ha,hn,hc,more,r,obj,lit,permit,credit,?_⟩
  rintro rfl
  exact ⟨r,fun u w irq => ⟨total r obj lit permit credit u w irq,
    fun _ => offered r obj lit permit credit⟩⟩

#print axioms atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
