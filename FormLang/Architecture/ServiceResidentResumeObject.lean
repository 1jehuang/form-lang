import FormLang.Architecture.ServiceResidentRepeat
import FormLang.Architecture.ServiceResidentRepeatExact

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

/-- Low memory in the fixed 64-bit resident projection. -/
theorem low (p : Repeat.Handoff (h := h) r u w irq m v o) (q : Nat) (lo : q < 0x101000) :
    o.sel.m.mem q = x.m.mem q := by
  have first := p.boundary false
  obtain ⟨_,_,_,_,_,_,_,leg⟩ := p
  have priv : ¬ Scheduler.Private q := by unfold Scheduler.Private; omega
  have gp : ¬ Scheduler.GP q := by unfold Scheduler.GP; omega
  refine (leg.keep q priv gp (by unfold Issue.Away; omega)).trans ?_
  refine (first.exterior q (by unfold Submit.Away; omega) (by unfold Echo.Scratch; omega) priv gp).trans ?_
  obtain ⟨_,_,_,_,_,_,_,_,settled,_,_,_,publication,_⟩ := r.visit.receipt.sent.origin.path
  exact (congrFun publication.memory q).trans (Renew.published_low settled q lo)

theorem reset (p : Repeat.Handoff (h := h) r u w irq m v o) (obj : Reclaim.Object x.m.mem) :
    Reclaim.Object o.sel.m.mem := obj.keep (low p)

#print axioms low
#print axioms reset

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
