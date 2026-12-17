import FormLang.Architecture.ServiceResidentPermitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {enabled m lo hi : Nat} {q : S} {ie : Bool}

theorem Accepted.state (h : Accepted r enabled u w irq k q) :
    Controller.Live ram nonce e.number bank [] (machine q) ∧
    Scheduler.Table (machine q) (Sys.Kernel.rec e.frame.owner) 0 ∧
    Controller.CleanStage (machine q) ∧ q.rx = Echo.cursor a+19 ∧
    q.sent = a.out ++ e.bytes nonce ++ Notify.payload e.number ∧
    q.reads ≥ a.first+66 ∧ Mask.word (w (q.rx-2)) (w (q.rx-1)) = requested a w := by
  obtain ⟨_, _, _, _, _, _, sent, rx, live, table, clean⟩ := h.cycle.search
  refine ⟨live, table, clean, rx, sent, ?_, ?_⟩
  · obtain ⟨_, _, _, _, reader, _, _, choice, _⟩ := h.arrival
    have := reader.polls.1
    have low := choice.low
    have high := choice.high
    omega
  · rw [rx]
    rfl

#print axioms Accepted.state

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
