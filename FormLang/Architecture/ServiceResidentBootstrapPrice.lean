import FormLang.Architecture.ServiceResidentBootstrapSource

namespace FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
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
open Roundtrip (Port Ready Turn Session Safe Final records Leg)
open ServiceResidentBus (Pulse ticks)
open Enroll.Fabric (overlay)
open Roundtrip (Result)

variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}

/-- Exact projected CPU ticks through the observed CALL, including the low-mask wait. -/
theorem Source.price (r : Source ram x ie st d irq q v h b s j y) :
    ∃ p lo, Enroll.Started ram x st d h p ∧ p.reads < lo ∧ lo < s.reads ∧
      s.reads-lo ≤ 1000000 ∧ Mask.Enough irq p.reads (lo-p.reads-1) ∧
      ticks q = Enroll.price p.reads h + Mask.acceptedCost (lo-p.reads) (s.reads-lo) +
        Submit.price b s.reads j := by
  obtain ⟨k,t,a,eq,time⟩ := r.origin
  obtain ⟨p,n,start,_,dec,cost⟩ := a.source
  have live : t.pc ≠ 0x1003da := by rw [a.pc]; decide
  cases dec with
  | refused _ _ e => exact False.elim (live e.pc)
  | stop _ _ e _ => exact False.elim (live e.toEnd.pc)
  | search pick _ _ _ =>
    rw [Relay.count] at cost
    rw [time, cost, eq]
    exact ⟨p,_,start,pick.low,pick.high,pick.cap,pick.interrupts,rfl⟩

#print axioms Source.price

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
