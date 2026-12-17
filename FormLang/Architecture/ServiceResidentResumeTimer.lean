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

private theorem publishedCount {v x : XSt} (mem : v.m.mem = x.m.mem) :
    counter v = counter (Scheduler.advance x) := by
  rw [(Scheduler.advance_frame x).count]
  unfold counter
  rw [mem]

private theorem single {x y : XSt} {e : Entry} {k : Nat}
    (paid : Controller.Measured x [e] y k) (small : counter x < e.number) :
    counter y = counter x + (ServiceResidentCalls.work e).toList.length ∧ counter y ≤ e.number := by
  rw [paid.count]
  refine ⟨?_, Nat.le_trans (Nat.add_le_add_left (List.length_filterMap_le _ [e]) _) small⟩
  cases h : ServiceResidentCalls.work e <;> simp [h]

theorem Served.timer {ram origin f h bank count v o a} (s : Served ram origin f h bank count v o a) :
    counter a.pub = counter o.sel + (ServiceResidentCalls.work o.entry).toList.length ∧
    counter a.pub ≤ o.entry.number := by
  have small : counter o.sel < o.entry.number := s.credit
  have le := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le small (Nat.le_of_eq s.number))
  have paid := single (s.work.settled.measure le) small
  have eq := publishedCount s.work.publish.memory
  exact ⟨eq.trans paid.1, Nat.le_trans (Nat.le_of_eq eq) paid.2⟩

#print axioms Served.timer
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
