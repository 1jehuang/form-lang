import FormLang.Architecture.ServiceResidentNotifyRow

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

theorem acknowledged (r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z) {s}
    (h : Advance.Cycle r.visit u w k (.scan s (Advance.finish gs y))) :
    s.sent = a.out ++ e.bytes nonce ∧ s.rx = Echo.cursor a+17 ∧
    a.first+52 ≤ s.reads ∧ s.reads ≤ a.first+52000000 := by
  generalize Advance.finish gs y = target at h
  cases h with
  | accepted ex link _ =>
    obtain ⟨_,_,_,_,a',_,_,before,first,_,p⟩ := link
    refine ⟨?_, ?_, ?_⟩
    · rw [p.ack.path.frame.1, p.sent.wire, Transmit.Slot.out, before]; rfl
    · rw [p.ack.rx, Echo.cursor, before]; rfl
    cases ex with
    | accepted tx rx =>
      obtain ⟨_, full, _, tl, th, _⟩ := tx.result
      have len := full.mp rfl
      simp only [↓reduceIte] at tl th
      have te := tx.reads
      have re := rx.reads
      have bounds := rx.plan.time
      omega

#print axioms acknowledged
end FormLang.Architecture.ServiceResidentWitnessElf.Notify
