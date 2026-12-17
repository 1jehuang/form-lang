import FormLang.Architecture.ServiceResidentRenewSeries

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

variable {ram origin f nonce st d j ops es xs slots ns rs}

/-- The final occurrence supplies both the drained row and its scheduled suffix. -/
theorem Series.closing (p : Series ram origin f nonce st d j ops es xs slots ns rs) :
    ∃ (i : Nat), ∃ e x a v bank fs t n z c, es[i]? = some e ∧ xs[i]? = some x ∧ slots[i]? = some a ∧
      ns[i]? = some n ∧ (Advance.upcoming rs)[i]? = some c ∧ i+1 = es.length ∧
      Literal x.m.mem ∧ ∃ r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z,
        ∃ m s lo hi, Scheduled r m s lo hi := by
  obtain ⟨i,e,a,he,ha,last,finish⟩ := p.ended
  obtain ⟨x,b,v,bank,fs,t,n,z,c,gs,tail,hx,hb,hn,hc,rest,r,lit⟩ := p.atIndex he
  have same := Option.some.inj (hb.symm.trans ha)
  subst b
  rw [last] at rest
  have empty := (List.append_eq_nil_iff.mp rest.symm).1
  subst gs
  have lt := (List.getElem?_eq_some_iff.mp he).choose
  have le : es.length ≤ i+1 := by
    have len := congrArg List.length last
    rw [List.length_drop, List.length_nil] at len
    exact Nat.le_of_sub_eq_zero len
  exact ⟨i,e,x,a,v,bank,fs,t,n,z,c,he,hx,ha,hn,hc,Nat.le_antisymm lt le,lit,r,
    Renew.scheduled r lit finish p.input⟩

#print axioms Series.closing

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
