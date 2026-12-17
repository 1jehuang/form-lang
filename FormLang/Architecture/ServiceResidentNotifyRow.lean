import FormLang.Architecture.ServiceResidentNotifyTimeline
import FormLang.Architecture.ServiceResidentNotifyFinish

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)

/-- All local executions start at the same indexed publication. Only the
approved tape is promised to contain a successful NEXT send. -/
structure Row (ram : BootByteWalk.Bytes) (origin : XSt) (f : Controller.Inputs)
    (nonce : Nat) (st d : Status) (j : Nat) (ops : List Traffic.Op)
    (x : XSt) (e : Entry) (c : Call) (gs : List Entry) (a : Transmit.Slot)
    (v : XSt) (bank : Sys.KService.Bank) (fs : List Sys.KServiceSession.Frame)
    (t : Transmit.S) (n : Nat) (z : Echo.S) : Prop where
  visit : Advance.Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z
  mark : Marker x.m.mem
  off : x.m.mem 0x109000 = 0
  due : Advance.remaining x e = 0 → ∃ k, Due nonce st j ops e a k

variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}

/-- A wire refusal is final. A selector hit lands at the next guard. Only
a drained selector continues into the two NEXT loops and possible RET. -/
inductive Cycle (r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z) (u w : Status) : Nat → Phase → Prop where
  | wire {m base wipe} : Advance.Cycle r.visit u w m (.wire (.post (.scrub base wipe))) →
      Cycle r u w m (post (.scrub base wipe))
  | hit {m s y} : gs ≠ [] → Advance.Cycle r.visit u w m (.scan s (Advance.finish gs y)) →
      Cycle r u w m (.shared (.scan s (Advance.finish gs y)))
  | drain {m s y k b} : gs = [] → Advance.Cycle r.visit u w m (.scan s (Advance.finish gs y)) →
      Finish origin y e.number u w s.reads s.rx s.sent k b → Cycle r u w (m+k) b

/-- Even if a different status or input history changes the cost of the
preceding ACK, use the receipt at that actual end and its own CPU. -/
theorem Row.restart (r : Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) {s}
    (p : Advance.Cycle r.visit u w k (.scan s (Advance.finish [] y))) :
    Start origin y e.number := by
  cases p with
  | accepted _ link passage =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := link
    exact start h r.mark r.off passage

theorem Row.total (r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z) (u w : Status) : ∃ k b, Cycle r u w k b := by
  obtain ⟨_,_,prior⟩ := r.visit.total u w
  cases prior with
  | refused ex => exact ⟨_,_,.wire (.refused ex)⟩
  | @accepted m s y ex link passage =>
    cases gs with
    | cons => exact ⟨_,_,.hit (by simp) (.accepted ex link passage)⟩
    | nil =>
      have c := Advance.Cycle.accepted (r := r.visit) ex link passage
      obtain ⟨_,_,path⟩ := (r.restart c).finish u w s.reads s.rx s.sent
      exact ⟨_,_,.drain rfl c path⟩

#print axioms Row
#print axioms Cycle
#print axioms Row.restart
#print axioms Row.total

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
