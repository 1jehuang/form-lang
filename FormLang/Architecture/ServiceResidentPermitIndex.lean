import FormLang.Architecture.ServiceResidentPermitBoot
import FormLang.Architecture.ServiceResidentPermitFirst
import FormLang.Architecture.ServiceResidentPermitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
theorem enrolled {ram cpu plan origin inputs st d j h b bs t u n p lo hi ie irq q replies}
    {y v last rs xs a k}
    (startup : Startup.Run ram cpu plan origin)
    (dispatch : Packet.Dispatch ram origin inputs st d j h b bs t u n p lo hi)
    (actual : Relay.execute origin ie st d irq q = some (.active v,replies))
    (stop : Relay.Terminal (.active v))
    (r : Issue.Result ram origin inputs h b bs t u n st j y v last rs xs a k) :
    Packet.Each (Has h.enabled) t.entries xs ∧ last.r 15 = h.enabled :=
  ordered r.path ((same r).trans (boot startup dispatch actual stop))

/-- The enable mask and code bytes are attached by the very same index
as the status and RX positions. Distinct occurrences may share an owner. -/
structure Series (ram : BootByteWalk.Bytes) (origin : XSt) (f : Controller.Inputs)
    (nonce enabled : Nat) (st d : Status) (j : Nat) (ops : List Traffic.Op)
    (es : List Entry) (xs : List XSt) (slots : List Transmit.Slot) (ns : List Nat)
    (rs : List Sys.KReady.Progress.Round) : Prop where
  renewal : Renew.Series ram origin f nonce st d j ops es xs slots ns rs
  allow : Packet.Each (Has enabled) es xs

theorem Series.atIndex {ram origin f nonce enabled st d j ops es xs slots ns rs}
    (h : Series ram origin f nonce enabled st d j ops es xs slots ns rs)
    {i : Nat} {e} (row : es[i]? = some e) :
    ∃ x a v bank fs t n z c gs tail, xs[i]? = some x ∧ slots[i]? = some a ∧
      ns[i]? = some n ∧ (Advance.upcoming rs)[i]? = some c ∧ es.drop (i+1) = gs ++ tail ∧
      Notify.Row ram origin f nonce st d j ops x e c gs a v bank fs t n z ∧
      Renew.Literal x.m.mem ∧ Has enabled x e := by
  obtain ⟨x,a,v,bank,fs,t,n,z,c,gs,tail,hx,rest⟩ := h.renewal.atIndex row
  obtain ⟨_,eq,ok⟩ := h.allow.atIndex row
  cases Option.some.inj (eq.symm.trans hx)
  obtain ⟨ha,hn,hc,more,p,lit⟩ := rest
  exact ⟨x,a,v,bank,fs,t,n,z,c,gs,tail,hx,ha,hn,hc,more,p,lit,ok⟩

#print axioms enrolled
#print axioms Series.atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
