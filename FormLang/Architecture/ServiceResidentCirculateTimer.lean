import FormLang.Architecture.ServiceResidentResume

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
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

private theorem publishedCount {v x : XSt} (mem : v.m.mem = x.m.mem) :
    counter v = counter (Scheduler.advance x) := by
  rw [(Scheduler.advance_frame x).count]
  unfold counter
  rw [mem]

/-- Exact timer charge in the fixed 64-bit resident projection. -/
theorem timer {ram f nonce count x e a} (p : Work ram f nonce count x e a)
    (small : counter x ≤ count) :
    counter a.pub = counter x + (ServiceResidentCalls.work e).toList.length ∧
    counter a.pub ≤ e.number := by
  obtain ⟨_, _, d⟩ := p.settled.projected
  have one : [e].filterMap ServiceResidentCalls.work = (ServiceResidentCalls.work e).toList := by
    cases h : ServiceResidentCalls.work e <;> simp [h]
  have paid := (publishedCount p.publish.memory).trans (p.settled.measure small).count
  refine ⟨paid.trans (congrArg (fun l => counter x + List.length l) one), ?_⟩
  exact Nat.le_trans (Nat.le_of_eq paid) (Nat.le_trans (Nat.add_le_add small (List.length_filterMap_le ServiceResidentCalls.work [e])) (Nat.le_of_eq d.number.symm))

theorem accepted_timer {ram f nonce count x e a} (p : Work ram f nonce count x e a)
    {origin u w i r out k z} (ack : Refusal.Exchange origin a.pub u w i r out k (.ack z))
    (saved : Refusal.Anchor origin x) (small : counter x ≤ count) :
    counter (Echo.machine z) = counter x + (ServiceResidentCalls.work e).toList.length ∧
    counter (Echo.machine z) ≤ e.number := by
  have eq := (p.post ack saved).2.2.2.1
  obtain ⟨paid, bound⟩ := timer p small
  exact ⟨eq.trans paid, Nat.le_trans (Nat.le_of_eq eq) bound⟩

#print axioms timer
#print axioms accepted_timer
end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
