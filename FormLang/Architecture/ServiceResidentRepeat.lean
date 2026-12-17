import FormLang.Architecture.ServiceResidentRepeatControl
import FormLang.Architecture.ServiceResidentRepeatCuts
import FormLang.Architecture.ServiceResidentRepeatErase
import FormLang.Architecture.ServiceResidentRepeatIdentity
import FormLang.Architecture.ServiceResidentRepeatMeasured
import FormLang.Architecture.ServiceResidentRepeatService
import FormLang.Architecture.ServiceResidentRepeatSpan
import FormLang.Architecture.ServiceResidentRepeatTiming
import FormLang.Architecture.ServiceResidentRepeatVolume

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
/-- Use the original results of Issue.Dispatch.permitted, not a second
installation or an assumed bank. At each occurrence ending a round, the
actual status, data and wake streams decide whether the *same publication*
can reach another admission, with no whole-batch sequence-space premise.
See prefix_run for all defined cuts and Cycle.erased for all OUT shapes. -/
theorem atIndex {ram origin f h b bs t after book st l y v z rs xs tariff k d ops slots ns}
    (result : Issue.Result ram origin f h b bs t after book st l y v z rs xs tariff k)
    (series : Permit.Series ram origin f h.nonce h.enabled st d l ops t.entries xs slots ns rs)
    {i : Nat} {e} (row : t.entries[i]? = some e) :
    ∃ x a pub bank fs p n endAt c gs tail, xs[i]? = some x ∧ slots[i]? = some a ∧
      ns[i]? = some n ∧ (Advance.upcoming rs)[i]? = some c ∧ t.entries.drop (i+1) = gs ++ tail ∧
      Notify.Row ram origin f h.nonce st d l ops x e c gs a pub bank fs p n endAt ∧
      Renew.Literal x.m.mem ∧ Permit.Has h.enabled x e ∧ Within x e ∧
      (gs = [] → ∃ r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs p n endAt,
        ∀ (u w : Status) (irq : Mask.Supply), Behavior (h := h) r u w irq ∧
        ∀ ie : Bool,
          (∃ j io q, drive origin ie u w irq j (latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some (.issue io q) ∧
            Issue.exit q.pc) ↔ e.number < 2^64-1 ∧ ∃ m, Permit.requested a w ≠ 0 ∧ Permit.requested a w &&& h.enabled = Permit.requested a w ∧
            ∃ n s lo hi b j, Notify.Cycle r u w n (.send s) ∧ Permit.Sample u w irq s lo hi ∧
              Submit.ReadyRows h (Permit.requested a w) u w hi (Echo.cursor a+19) j b ∧
              m = n+Mask.acceptedCost (lo-s.reads) (hi-lo)+Submit.price b hi j) := by
  obtain ⟨x,a,pub,bank,fs,p,n,endAt,c,gs,tail,hx,ha,hn,hc,more,r,lit,permit,credit⟩ :=
    authorized result series row
  refine ⟨x,a,pub,bank,fs,p,n,endAt,c,gs,tail,hx,ha,hn,hc,more,r,lit,permit,credit,?_⟩
  rintro rfl
  exact ⟨r,fun u w irq => ⟨total r lit permit credit u w irq,
    fun ie => can_issue r lit permit credit ie u w irq⟩⟩

#print axioms atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
