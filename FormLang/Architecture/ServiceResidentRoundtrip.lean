import FormLang.Architecture.ServiceResidentRoundtripAccount
import FormLang.Architecture.ServiceResidentRoundtripAllowed
import FormLang.Architecture.ServiceResidentRoundtripClassify
import FormLang.Architecture.ServiceResidentRoundtripCut
import FormLang.Architecture.ServiceResidentRoundtripIdle
import FormLang.Architecture.ServiceResidentRoundtripIsolate
import FormLang.Architecture.ServiceResidentRoundtripMeter
import FormLang.Architecture.ServiceResidentRoundtripPrice
import FormLang.Architecture.ServiceResidentRoundtripTraffic

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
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
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
/-- At any drained occurrence in the original dispatch, the next exchange
starts on the published CPU. Either that exchange fails closed, or a single
continuous session covers every later mask, loaded batch and stop. The
initial indexed source still needs boot, dispatch and schedule evidence;
the new status/data/interrupt streams require no success premise. -/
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
      (gs = [] → ∃ r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs p n endAt,
        ∀ (u w : Status) (irq : Mask.Supply), Continuation (h := h) r u w irq) := by
  obtain ⟨x,a,pub,bank,fs,p,n,endAt,c,gs,tail,hx,ha,hn,hc,more,r,obj,lit,allow,small,_⟩ :=
    Circulate.atIndex boot actual pick result series row
  refine ⟨x,a,pub,bank,fs,p,n,endAt,c,gs,tail,hx,ha,hn,hc,more,r,?_⟩
  rintro rfl
  exact ⟨r,classify (h := h) r obj lit allow small⟩

#print axioms atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
