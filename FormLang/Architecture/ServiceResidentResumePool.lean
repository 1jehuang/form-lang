import FormLang.Architecture.ServiceResidentResumeServe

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

/-- Selection preserves DONE, NEXT and the idle token in the fixed resident projection. -/
theorem retained (p : Repeat.Handoff (h := h) r u w irq m v o) (lit : Renew.Literal x.m.mem) :
    Renew.Literal o.sel.m.mem ∧ Notify.Marker o.sel.m.mem ∧ o.sel.m.mem 0x109000 = 0 := by
  refine ⟨lit.keep (low p), r.mark.keep (low p 0x1007d0 (by decide)), ?_⟩
  have first := p.boundary false
  obtain ⟨_,_,_,_,_,_,_,leg⟩ := p
  have priv : ¬ Scheduler.Private 0x109000 := by unfold Scheduler.Private; decide
  have gp : ¬ Scheduler.GP 0x109000 := by unfold Scheduler.GP; decide
  refine (leg.keep 0x109000 priv gp (by unfold Issue.Away; omega)).trans ?_
  refine (first.exterior 0x109000 (by unfold Submit.Away; omega) (by unfold Echo.Scratch; omega) priv gp).trans ?_
  obtain ⟨_,_,_,_,_,_,_,_,settled,_,_,_,publication,_⟩ := r.visit.receipt.sent.origin.path
  exact (congrFun publication.memory 0x109000).trans (Notify.published_idle r.off settled)

#print axioms retained

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
