import FormLang.Architecture.ServiceResidentPermitIndex
import FormLang.Architecture.ServiceResidentPermitAdmit
import FormLang.Architecture.ServiceResidentRenewSlot

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {enabled m lo hi : Nat} {q : S} {ie : Bool}

theorem closed (r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Has enabled x e) (stop : Renew.Scheduled r m s lo hi)
    (ie : Bool) (irq : Mask.Supply) (k : Nat) (q : S) (pc : q.pc = 0x11e4c0) :
    Renew.drive origin ie st d irq k (Notify.beginAt v a.first (Echo.cursor a) a.out) ≠
      some (Notify.post (.active q)) := by
  intro run
  have accepted := (observe r lit permit ie).mpr ⟨run, pc⟩
  exact accepted.nonempty ((Sample.offset stop.reader d).symm.trans stop.stop)

theorem Series.closing {ram origin f nonce enabled st d j ops es xs slots ns rs}
    (p : Series ram origin f nonce enabled st d j ops es xs slots ns rs) :
    ∃ (i : Nat), ∃ e x a v bank fs t n z c, es[i]? = some e ∧ xs[i]? = some x ∧ slots[i]? = some a ∧
      ns[i]? = some n ∧ (Advance.upcoming rs)[i]? = some c ∧ i+1 = es.length ∧
      Has enabled x e ∧ Renew.Literal x.m.mem ∧ ∃ r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z,
        ∃ m s lo hi, Renew.Scheduled r m s lo hi ∧ requested a d = 0 := by
  obtain ⟨i,e,x,a,v,bank,fs,t,n,z,c,he,hx,ha,hn,hc,last,lit,r,m,s,lo,hi,stop⟩ := p.renewal.closing
  obtain ⟨_,eq,ok⟩ := p.allow.atIndex he
  cases Option.some.inj (eq.symm.trans hx)
  exact ⟨i,e,_,a,v,bank,fs,t,n,z,c,he,hx,ha,hn,hc,last,ok,lit,r,m,s,lo,hi,stop,
    (Sample.offset stop.reader d).symm.trans stop.stop⟩

#print axioms closed
#print axioms Series.closing

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
