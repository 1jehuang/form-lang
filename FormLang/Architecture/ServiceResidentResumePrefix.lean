import FormLang.Architecture.ServiceResidentResumeFront
import FormLang.Architecture.ServiceResidentResumeQuiet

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
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Repeat.Visit}
variable {rep : Report} {ie : Bool} {billIO : Nat} {last : Refusal.State}
variable {ph : Phase}

/-- Exhaust all defined first-segment cuts. The guest and wire suffixes
are indexed by this same event and report; see Work.resumed and Delivery.wire_at. -/
theorem prefix_run (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (obj : Reclaim.Object x.m.mem)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e) (small : Repeat.Within x e)
    (run : drive origin ie u w irq k (latch (Repeat.latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)))) = some ph) :
    OldCut (h := h) r ie u w irq k ph ∨
      ∃ m v o rep billIO last j, Delivery (h := h) r u w irq m v o rep billIO last ∧
        k = m+o.span+j ∧ Later ram (f e.number) h.nonce o.sel o.entry rep (Repeat.channels v) j ph := by
  rcases total r obj lit permit small u w irq with ⟨m,_,early⟩ | ⟨m,v,o,rep,billIO,last,dly⟩ | idle
  · obtain ⟨p,out⟩ := early.execute ie
    have le := (exact_time p out k).1.mp (by rw [run]; exact nofun)
    exact .inl (before early.cycle run le)
  · rcases dly.first run with old | ⟨j,h⟩
    · exact .inl old
    · exact .inr ⟨m,v,o,rep,billIO,last,j,dly,h⟩
  · obtain ⟨q,_,nonterminal,path⟩ := idle.prior run
    obtain ⟨_,_,old,ready,park⟩ := idle
    exact .inl ⟨q,Option.some.inj (run.symm.trans (prior path)),path,
      .inr ⟨nonterminal,fun left => (Repeat.waiting lit permit old ready park path left).2⟩⟩

/-- Exactly the raw complete offer and serial room. No additional ticket,
credit, guest success, ACK or interrupt condition gates a response attempt. -/
theorem offered (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (obj : Reclaim.Object x.m.mem)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e) (small : Repeat.Within x e) :
    (∃ v o rep billIO last, Delivery (h := h) r u w irq m v o rep billIO last) ↔
    e.number < 2^64-1 ∧ Permit.requested a w ≠ 0 ∧ Permit.requested a w &&& h.enabled = Permit.requested a w ∧
      ∃ n s lo hi b j, Notify.Cycle r u w n (.send s) ∧ Permit.Sample u w irq s lo hi ∧
        Submit.ReadyRows h (Permit.requested a w) u w hi (Echo.cursor a+19) j b ∧
        m = n+Mask.acceptedCost (lo-s.reads) (hi-lo)+Submit.price b hi j := by
  constructor
  · rintro ⟨v,o,rep,billIO,last,p⟩
    exact ⟨p.served.room,(Repeat.offered r lit permit small).mp ⟨v,o,p.handoff⟩⟩
  · rintro ⟨room,raw⟩
    obtain ⟨v,o,ho⟩ := (Repeat.offered r lit permit small).mpr raw
    exact ⟨v,o,deliver ho obj lit room⟩

#print axioms prefix_run
#print axioms offered

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
