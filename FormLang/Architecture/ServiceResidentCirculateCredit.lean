import FormLang.Architecture.ServiceResidentCirculateBoundary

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
/-- What must survive across the live mask reader in addition to the
outer-framing invariants of Refill.Start. No reset of the object, timer,
serial or bank occurs at this boundary. -/
structure Credit (q : XSt) (count : Nat) : Prop where
  words : Issue.Words q
  object : Reclaim.Object q.m.mem
  literal : Renew.Literal q.m.mem
  marker : Notify.Marker q.m.mem
  inactive : q.m.mem 0x109000 = 0
  metered : counter q ≤ count
  fit : count < 2^64

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}

theorem credit (p : Permit.Accepted r h.enabled u w irq k s)
    (obj : Reclaim.Object x.m.mem) (lit : Renew.Literal x.m.mem) (small : Repeat.Within x e) :
    Credit (machine s) e.number := by
  obtain ⟨_,_,⟨view,old⟩,_⟩ := p.cycle.cut (p.cycle.execute false).1
  have eq : ⟨s.reads,s.rx,s.sent,machine s⟩ = view := Option.some.inj old.seen
  subst view
  obtain ⟨_,_,_,_,_,_,_,_,settled,_,_,_,publication,_⟩ := r.visit.receipt.sent.origin.path
  have same (i) (hi : i ≤ 0x109000) : (machine s).m.mem i = pub.m.mem i :=
    old.exterior i (by unfold Echo.Scratch; omega) (by unfold Scheduler.Private; omega)
      (by unfold Scheduler.GP; omega)
  have low (i) (hi : i < 0x101000) : (machine s).m.mem i = x.m.mem i :=
    (same i (by omega)).trans ((congrFun publication.memory i).trans (Renew.published_low settled i hi))
  exact ⟨Repeat.words p, obj.keep low, lit.keep low, r.mark.keep (low _ (by decide)),
    (same _ (Nat.le_refl _)).trans ((congrFun publication.memory _).trans (Notify.published_idle r.off settled)),
    Repeat.meter p small, Repeat.fit r⟩

#print axioms credit

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
