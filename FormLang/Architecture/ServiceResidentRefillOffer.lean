import FormLang.Architecture.ServiceResidentRefillProbe

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {ph : Phase} {ie : Bool}

theorem offered (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e) (ie : Bool) :
    (∃ v : S, drive origin ie u w irq m (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some (.read (.active v)) ∧ v.pc = 0x11ec40) ↔
      Permit.requested a w ≠ 0 ∧ Permit.requested a w &&& h.enabled = Permit.requested a w ∧
      ∃ n s lo hi b j, Notify.Cycle r u w n (.send s) ∧ Permit.Sample u w irq s lo hi ∧
        Submit.ReadyRows h (Permit.requested a w) u w hi (Echo.cursor a+19) j b ∧
        m = n+Mask.acceptedCost (lo-s.reads) (hi-lo)+Submit.price b hi j := by
  constructor
  · rintro ⟨v,run,pc⟩
    obtain ⟨k,q,b,j,y,time,p,loaded⟩ := (probe (h := h) r lit permit ie pc).mp run
    obtain ⟨n,s,lo,prior,_,_,_,choice,cost⟩ := p.arrival
    have rows := loaded.input
    rw [p.registers.2.2.2.2.1,p.state.2.2.2.1] at rows
    exact ⟨p.nonempty,p.subset,n,s,lo,q.reads,b,j,prior,
      ⟨choice.polls.low,choice.polls.high,choice.interrupts⟩,rows,by rw [time,cost]⟩
  · rintro ⟨nz,ok,n,s,lo,hi,b,j,prior,sample,rows,time⟩
    obtain ⟨q,p,reads⟩ := Permit.accept permit lit prior sample nz ok
    rw [← p.registers.2.2.2.2.1,← reads,← p.state.2.2.2.1] at rows
    obtain ⟨y,v,loaded⟩ := (start (h := h) p).load rows
    have pc := loaded.scan.entry.2.1
    exact ⟨v,(probe (h := h) r lit permit ie pc).mpr
      ⟨_,q,b,j,y,by rw [reads,time],p,loaded⟩,pc⟩

#print axioms offered

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
