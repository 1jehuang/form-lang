import FormLang.Architecture.ServiceResidentCirculateBatch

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
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {rows : List Row} {out : End}

/-- The requested mask and the actual packet reader determine this batch.
There is no second header, scheduler seed or ACK supply. -/
def Issued (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (u w : Status) (irq : Mask.Supply)
    (m : Nat) (s : S) (b : Batch) (j : Nat) (y v : S) (rows : List Row) (out : End) : Prop :=
  ∃ k, m = k + Submit.price b s.reads j ∧ Permit.Accepted r h.enabled u w irq k s ∧
    BatchRun ram origin h f e.frame.owner e.number bank s u w b j y v rows out

theorem Issued.call (p : Issued (h := h) r u w irq m s b j y v rows out) :
    Refill.Cycle (h := h) r u w irq m (.read (.active v)) := by
  obtain ⟨k,rfl,accepted,run⟩ := p
  exact .refill accepted (.probe run.loaded)

theorem Issued.entered (p : Issued (h := h) r u w irq m s b j y v rows out) (ie : Bool) :
    Repeat.drive origin ie u w irq m
      (Repeat.latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) =
      some (.scan (Repeat.channels v) (start true (machine y))) := by
  obtain ⟨run,stop⟩ := p.call.execute ie
  obtain ⟨_,_,_,path⟩ := p
  have front := Repeat.prior run
  rw [show Repeat.latch (.read (.active v)) = Repeat.enter v from
        ite_eq_left (show v.pc = 0x11ec40 from stop),path.called] at front
  exact front

/-- No headroom condition: a validly loaded batch may have to scrub on
its first selector hit. There is no constraint on the later wire input. -/
theorem offered (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (obj : Reclaim.Object x.m.mem)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e) (small : Repeat.Within x e) :
    (∃ s b j y v rows out, Issued (h := h) r u w irq m s b j y v rows out) ↔
      Permit.requested a w ≠ 0 ∧ Permit.requested a w &&& h.enabled = Permit.requested a w ∧
      ∃ n s lo hi b j, Notify.Cycle r u w n (.send s) ∧ Permit.Sample u w irq s lo hi ∧
        Submit.ReadyRows h (Permit.requested a w) u w hi (Echo.cursor a+19) j b ∧
        m = n+Mask.acceptedCost (lo-s.reads) (hi-lo)+Submit.price b hi j := by
  rw [← Refill.offered (h := h) r lit permit false]
  constructor
  · rintro ⟨_,_,_,_,v,_,_,p⟩
    exact ⟨v,p.call.execute false⟩
  · rintro ⟨v,run,pc⟩
    obtain ⟨k,s,b,j,y,time,p,read⟩ := (Refill.probe (h := h) r lit permit false pc).mp run
    obtain ⟨rows,out,path⟩ := batch (credit p obj lit small) read f
    exact ⟨s,b,j,y,v,rows,out,k,time,p,path⟩

#print axioms Issued.call
#print axioms Issued.entered
#print axioms offered

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
