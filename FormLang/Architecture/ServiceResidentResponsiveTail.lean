import FormLang.Architecture.ServiceResidentResponsiveEndpoint

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {cap : Nat}

/-- Any prefix that actually executed can be continued to OUT. An arbitrary
suffix of the remaining CPU length may include more exterior events. At the
first stopping point we retain the existing device replies, and all later
charges refer to the same service continuation and the same tapes. -/
theorem Frontier.extend {v u rs} (front : Frontier ram x ie st d irq n v)
    (boot : Startup.Run ram cpu plan x) (live : ResponsiveInput st irq)
    (defined : Relay.execute x ie st d irq q = some (u,rs)) :
    ticks q ≤ n ∧ ∀ tail, ticks tail = n - ticks q →
    ∃ w more, Relay.run x ie st d irq tail u = some (w,more) ∧
      Relay.execute x ie st d irq (q ++ tail) = some (w,rs ++ more) ∧
      Relay.Terminal w ∧ rs ++ more = (Nonce.Shared.traffic x (q ++ tail)).2 ∧
      ∀ f, ∃ k t, Finish ram x ie st d irq (q ++ tail) f w k t ∧ n ≤ k ∧ Clean x t := by
  have le := (front.clock.accepted q).mp (by rw [defined]; simp)
  refine ⟨le,?_⟩
  intro tail len
  have eq : ticks q + ticks tail = n := by omega
  have count := (ServiceResidentBus.ticks_append q tail).trans eq
  obtain ⟨more,rest,receipts⟩ := front.clock.resume defined tail eq
  obtain ⟨w,all,actual,done,_,service⟩ := front.atTicks boot live _ count
  have pair := Option.some.inj (actual.symm.trans (front.clock.finish _ count))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  exact ⟨_,more,rest,by rw [receipts]; exact actual,done,receipts,service⟩

#print axioms Frontier.extend

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
