import FormLang.Architecture.ServiceResidentResponsivePoll

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source Run log Endpoint Released)

open ServiceResidentWipe

theorem chosen {st d irq s lo t cap} (w : Window st cap) (c : Done.Choice st d irq s lo t) :
    Mask.acceptedCost (lo-s.reads) (t.reads-lo) ≤ pickLimit cap := by
  have l := low w c.polls.low
  have b := (Mask.charge (Nat.sub_pos_of_lt c.low) (Nat.sub_pos_of_lt c.high) c.cap).2.2.2
  unfold pickLimit
  omega

theorem refused {st d cap n} {s t : S} (w : Window st cap) (a : Mask.Cause st d s t)
    (u : n ≤ 8*(t.reads-s.reads)+36) : n ≤ readerLimit cap := by
  unfold readerLimit pickLimit
  cases a with
  | low p _ => have l := low w p; omega
  | high p q _ | denied p q _ _ =>
    have l := low w p
    have h := high q
    omega

theorem stop_bill {st d irq s lo t cap count j ok ops} (w : Window st cap)
    (c : Done.Choice st d irq s lo t)
    (p : Traffic.Walk st t.reads (Traffic.send (Sys.KResident.done count)) j ok ops) :
    Mask.acceptedCost (lo-s.reads) (t.reads-lo) + Done.bill st t.reads j ok ops.length ≤
      readerLimit cap := by
  refine Nat.add_le_add (chosen w c) ?_
  cases ok with
  | true => exact ((Done.bound p).1 rfl).2.2.1
  | false => exact Nat.le_trans ((Done.bound p).2 rfl).2.2 (by decide)

#print axioms chosen
#print axioms refused
#print axioms stop_bill

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
