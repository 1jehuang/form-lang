import FormLang.Architecture.ServiceResidentNotifyIndex
import FormLang.Architecture.ServiceResidentNotifyExecute

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}

theorem Row.scheduled (r : Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) :
    ∃ y k t', Advance.Passage origin x e c [] z y ∧ Due nonce st j ops e a k ∧
      Outcome origin y e.number st z.reads z.rx z.sent k true (Traffic.advance e.number) t' ∧
      Cycle r st d (a.cost+n+286+bill st z.reads k true 12) (.send t') ∧ Mask.Start origin t' ∧
      t'.sent = a.out ++ e.bytes nonce ++ payload e.number ∧
      t'.rx = Echo.cursor a + 17 ∧ t'.reads = k := by
  obtain ⟨y, passage, prior⟩ := r.visit.scheduled
  obtain ⟨k, due⟩ := r.due (passage.drained r.visit.receipt).1
  have ack := r.visit.receipt.ack
  have walk := due.send
  rw [← ack.reads] at walk
  obtain ⟨s, result⟩ := (r.restart prior).send z.rx z.sent walk
  refine ⟨y, k, s, passage, due, result, ?_, result.success rfl, ?_,
    result.rx.trans ack.rx, result.reads⟩
  · have len : (Traffic.advance e.number).length = 12 := by
      simp [Traffic.advance, Traffic.send, putLE]
      decide +kernel
    have finish := Finish.sent (d := d) result
    rw [len] at finish
    exact .drain rfl prior finish
  · rw [result.sent, ack.path.frame.1, r.visit.receipt.sent.wire]
    change (a.out ++ e.bytes nonce) ++ (Traffic.send (payload e.number)).map Traffic.Op.byte = _
    simp [Traffic.send, List.map_map, Function.comp_def, Traffic.Op.byte]

theorem Row.hit (r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z)
    (ne : gs ≠ []) : ∃ y, Advance.Passage origin x e c gs z y ∧
      Cycle r st d (a.cost+n+Advance.ticks c gs) (.shared (.scan z (Advance.finish gs y))) := by
  obtain ⟨y, passage, prior⟩ := r.visit.scheduled
  exact ⟨y, passage, .hit ne prior⟩

#print axioms Row.scheduled
#print axioms Row.hit

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
