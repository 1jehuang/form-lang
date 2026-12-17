import FormLang.Architecture.ServiceResidentRoundtripAnchor
import FormLang.Architecture.ServiceResidentRoundtripHorizon

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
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
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {st d l ops x e a pub bank fs t n z} {c : Call} {y : XSt}
variable {u w : Status} {irq : Mask.Supply} {k : Nat}

/-- From the indexed publication, either its exchange itself fails or
we reach a complete live session. The initial exchange and every later
turn see the same status and RX streams at the retained offsets. -/
def Continuation (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (u w : Status) (irq : Mask.Supply) :=
  (∃ k base scrub, Advance.Cycle r.visit u w k (.wire (.post (.scrub base scrub))) ∧
    Erased false base scrub) ∨
  ∃ k last y xs dst, Advance.Cycle r.visit u w k (.scan last (Advance.finish [] y)) ∧
    Session ram origin h f u w irq ⟨e.frame.owner,e.number,bank,y,Circulate.after last⟩ xs dst ∧
    Final dst ∧ Safe ram origin h u w irq dst ∧ xs.length ≤ 2^64 - e.number

theorem classify (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (obj : Reclaim.Object x.m.mem) (lit : Renew.Literal x.m.mem)
    (allow : Permit.Has h.enabled x e) (small : Repeat.Within x e)
    (u w : Status) (irq : Mask.Supply) : Continuation (h := h) r u w irq := by
  obtain ⟨_,_,path⟩ := r.visit.total u w
  cases path with
  | refused bad =>
    obtain ⟨out,_,clear,rest⟩ := bad.erased
    exact .inl ⟨_,_,_,.refused bad,out,clear,rest⟩
  | accepted ex link sel =>
    have start := port (h := h) r obj lit allow small link sel
    obtain ⟨_,_,session,last,safe,len⟩ := closed start f u w irq
    exact .inr ⟨_,_,_,_,_,.accepted ex link sel,session,last,safe,len⟩

#print axioms Continuation
#print axioms classify

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
