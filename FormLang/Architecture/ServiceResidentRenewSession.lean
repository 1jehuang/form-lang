import FormLang.Architecture.ServiceResidentRenewCharge
import FormLang.Architecture.ServiceResidentRenewClosure
import FormLang.Architecture.ServiceResidentRenewCount
import FormLang.Architecture.ServiceResidentRenewSlot
import FormLang.Architecture.ServiceResidentRenewSuccess

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open ServiceResidentWipe
open ServicePilotLiveDecode (bytes)
/-- Follow the last scheduled occurrence, not a lookup by owner. The full
approved streams and count are recovered from any observed terminal cut.
The clock starts at that occurrence's publication, not at boot. -/
theorem Series.shutdown {input output h rounds es u ram origin f st d j xs slots ns rs}
    (ok : Sys.KResident.Session input output h rounds es u)
    (schedule : Series ram origin f h.nonce st d j (Traffic.schedule h rounds) es xs slots ns rs) :
    ∃ (i : Nat), ∃ e x a v bank fs t n z c, es[i]? = some e ∧ xs[i]? = some x ∧
      slots[i]? = some a ∧ ns[i]? = some n ∧ (Advance.upcoming rs)[i]? = some c ∧
      i+1 = es.length ∧ e.number = es.length ∧ e.number = u.count ∧ e.number < 2^64 ∧
      Literal x.m.mem ∧
      ∃ r : Notify.Row ram origin f h.nonce st d j (Traffic.schedule h rounds) x e c [] a v bank fs t n z,
      ∃ m s lo hi, Scheduled r m s lo hi ∧ s.rx+2 = input.length ∧
      s.sent ++ Sys.KResident.done u.count = output ∧
      ∀ irq ie, ((∃ k b, drive origin ie st d irq k (Notify.beginAt v a.first (Echo.cursor a) a.out) = some b ∧ Notify.Final b) ↔
        Mask.Enough irq s.reads (lo-s.reads-1)) ∧
      ∀ k b, drive origin ie st d irq k (Notify.beginAt v a.first (Echo.cursor a) a.out) = some b → Notify.Final b →
        k = duration st m s.reads lo hi j ∧
        ∃ q, b = Notify.post (.scrub q (Done.last q true)) ∧ Cycle r st d irq k b ∧
          q.reads = j ∧ q.rx = input.length ∧ q.sent = output ∧ q.ax = 1 ∧ q.pc = 0x1003da ∧
          (Done.last q true).out = some (0xf4,0x10) ∧
          Cleared (Scrub.ram (bytes (machine q)) (Done.last q true).stores) := by
  obtain ⟨i,e,x,a,v,bank,fs,t,n,z,c,he,hx,ha,hn,hc,last,lit,r,m,s,lo,hi,p⟩ := schedule.closing
  obtain ⟨num,live,fit⟩ := count ok he last
  obtain ⟨low,sent⟩ := p.streams ok rfl live
  refine ⟨i,e,x,a,v,bank,fs,t,n,z,c,he,hx,ha,hn,hc,last,num,live,fit,lit,r,m,s,lo,hi,p,
    low,sent,fun irq ie => ⟨p.completes irq ie,?_⟩⟩
  intro k b ran fin
  obtain ⟨time,q,rfl,cycle,reads,rx,tx,ax,pc⟩ := p.result ran fin
  obtain ⟨out,clean,_⟩ := success cycle
  have order := Traffic.ordered ok
  exact ⟨time,q,rfl,cycle,reads,rx.trans (congrArg List.length order.rx),tx.trans order.tx,
    ax,pc,out,clean⟩

#print axioms Series.shutdown

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
