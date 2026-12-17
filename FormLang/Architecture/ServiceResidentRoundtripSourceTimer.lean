import FormLang.Architecture.ServiceResidentRoundtripPort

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
private theorem publishedCount {v x : XSt} (mem : v.m.mem = x.m.mem) :
    counter v = counter (Scheduler.advance x) := by
  rw [(Scheduler.advance_frame x).count]
  unfold counter
  rw [mem]

variable {ram f nonce st d j ops x e a pub bank fs t n z}
variable {origin : XSt} {c : Call} {y : XSt}

/-- Exact charge across publication, ACK and selection in the fixed 64-bit projection. -/
theorem source_timer (p : Echo.Receipt ram f nonce st d j ops x e a pub bank fs t n z)
    (q : Advance.Passage origin x e c [] z y) (small : Repeat.Within x e) :
    counter y = counter x + (ServiceResidentCalls.work e).toList.length ∧ counter y ≤ e.number := by
  have ack : counter (Echo.machine z) = counter pub := by
    have mem := (p.safe p.ack.path.run).2.2.2.1 0x117018 (by unfold Echo.Scratch; decide)
    have tx : (Transmit.machine t).m.mem = pub.m.mem := p.sent.path.frame.2.2.1
    exact mem.trans (congrFun tx _)
  obtain ⟨k,_,_,_,_,b,_,_,paid,_,_,_,published,_⟩ := p.sent.origin.path
  obtain ⟨_,_,delivery⟩ := paid.projected
  have le : counter x ≤ k := Nat.le_of_lt_succ (delivery.number ▸ small : counter x < k + 1)
  have charge := (q.frame.count.trans ack).trans ((publishedCount published.memory).trans
    (paid.measure le).count)
  have one : [e].filterMap ServiceResidentCalls.work = (ServiceResidentCalls.work e).toList := by
    cases h : ServiceResidentCalls.work e <;> simp [h]
  refine ⟨charge.trans (congrArg (fun l => counter x + List.length l) one), ?_⟩
  exact Nat.le_trans (Nat.le_of_eq charge)
    (Nat.le_trans (Nat.add_le_add_left (List.length_filterMap_le _ [e]) _) small)

#print axioms source_timer
end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
