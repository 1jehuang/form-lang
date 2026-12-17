import FormLang.Architecture.ServiceResidentRenewScheduled
import FormLang.Architecture.ServiceResidentRenewOrder

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Round)

/-- A schedule of approved publications with a distinguished last
occurrence. In particular its NEXT and DONE are not those of another
occurrence of the same owner. -/
structure Series (ram : BootByteWalk.Bytes) (origin : XSt) (f : Controller.Inputs)
    (nonce : Nat) (st d : Status) (j : Nat) (ops : List Traffic.Op)
    (es : List Entry) (xs : List XSt) (slots : List Transmit.Slot) (ns : List Nat)
    (rs : List Round) : Prop where
  rows : Notify.Series ram origin f nonce st d j ops es xs slots ns rs
  present : Packet.Each Present es xs
  ended : Ended nonce ops es slots
  input : ServiceResident.Raw.Follows d 0 ops

variable {ram origin f nonce st d j ops es xs slots ns rs}

theorem Series.atIndex (p : Series ram origin f nonce st d j ops es xs slots ns rs) {i : Nat} {e} (row : es[i]? = some e) :
    ∃ x a v bank fs t n z c gs tail, xs[i]? = some x ∧ slots[i]? = some a ∧
      ns[i]? = some n ∧ (Advance.upcoming rs)[i]? = some c ∧ es.drop (i+1) = gs ++ tail ∧
      Notify.Row ram origin f nonce st d j ops x e c gs a v bank fs t n z ∧ Literal x.m.mem := by
  obtain ⟨x,a,v,bank,fs,t,n,z,c,gs,tail,hx,ha,hn,hc,rest,r⟩ := p.rows.atIndex row
  obtain ⟨_,hy,obj⟩ := p.present.atIndex row
  cases Option.some.inj (hy.symm.trans hx)
  exact ⟨_,a,v,bank,fs,t,n,z,c,gs,tail,hx,ha,hn,hc,rest,r,obj⟩

#print axioms Series.atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
