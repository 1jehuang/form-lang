import FormLang.Architecture.ServiceResidentResumeObject
import FormLang.Architecture.ServiceResidentResumeGate
import FormLang.Architecture.ServiceResidentResumePorts
import FormLang.Architecture.ServiceResidentResumeSettle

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

/-- Enter on the reached refill CPU. Even a cancellation or malformed
packet publishes a response; only a full serial takes the scrub path. -/
theorem serve (p : Repeat.Handoff (h := h) r u w irq m v o) (obj : Reclaim.Object x.m.mem)
    (room : e.number < 2^64-1) : ∃ rep, Served ram origin f h bank e.number v o rep := by
  have code := reset p obj
  have anchor := armed p
  obtain ⟨_,_,_,_,_,_,accepted,leg⟩ := p
  have clean := (Repeat.kept accepted leg.loaded).stage.transport leg.pick.frame
  obtain ⟨io,flag⟩ := ports leg
  obtain ⟨guard,g⟩ := gate leg
  have d := leg.decision
  generalize ht : o.ticks = k, he : o.finish = q at d
  cases d with
  | exhausted _ eq => exact False.elim (Nat.ne_of_lt room eq)
  | ready first fit credit banked settled =>
    obtain ⟨dst,pub,work⟩ := settle settled g code io clean
    exact ⟨_,work,first,fit,credit,leg.number,banked,ht,he,anchor,flag⟩

theorem available (p : Repeat.Handoff (h := h) r u w irq m v o) (obj : Reclaim.Object x.m.mem) :
    (∃ rep, Served ram origin f h bank e.number v o rep) ↔ e.number < 2^64-1 :=
  ⟨fun ⟨_,s⟩ => s.room, serve p obj⟩

#print axioms serve
#print axioms available

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
