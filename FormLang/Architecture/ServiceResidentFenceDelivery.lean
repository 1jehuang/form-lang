import FormLang.Architecture.ServiceResidentFenceContract

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {cpu origin x y z : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s t v w : S} {i j k l m n r nonce : Nat}
variable {f : Controller.Inputs} {bank : Bank} {e : Entry} {es : List Entry} {a : Report}
variable {rows : List Row} {out : End} {io : Channels} {first : Bool}
variable {xs : List Leg} {dst : Result} {p : Port} {u : Scrub.S}

/-- Apply to either branch of Fulfill.Guarantee (immediate or scheduled).
There is a single handoff time. Choose the pulse stream and then the guest
devices. The cleared image is that of the same accepted execution. -/
theorem delivered {old visits final fresh bs tape} (c : Contract ram origin)
    (ok : Fulfill.Delivered ram origin st d irq n h old visits final fresh bs tape) :
    ∃ k, ∀ ie q, ticks q = k → ∃ r rs,
      Relay.execute origin ie st d irq q = some (r,rs) ∧ Relay.Terminal r ∧
      Fulfill.Reached ram origin ie st d irq n h old visits final fresh tape q r bs ∧
      ∀ f, ∃ mem, Cleared mem ∧ Probes ram q rs mem ∧
        ((bs = [] ∧ mem = Done.Bus.memory r) ∨
          ∃ b bs' v s j y rows out xs t z, bs = b::bs' ∧ r = .active v ∧
            Bootstrap.Run ram origin ie st d irq q v h b s j y f rows out xs (.exit true t z) ∧
            Fulfill.Receipt ram origin h f st d n old visits final fresh bs tape (Bootstrap.log rows xs) t z ∧
            mem = memory (.exit true t z)) := by
  obtain ⟨k, _, limit⟩ := ok
  refine ⟨k, fun ie q time => ?_⟩
  obtain ⟨r, run, last, reach⟩ := (limit ie).2 q time
  refine ⟨r, _, run, last, reach, fun f => ?_⟩
  cases bs with
  | nil => exact ⟨_, reach.2.2.2.2.cleared, c.relay run, .inl ⟨rfl,rfl⟩⟩
  | cons b bs =>
    obtain ⟨v, s, j, y, rfl, _, all⟩ := reach
    obtain ⟨rows, out, xs, t, z, path, receipt⟩ := all f
    exact ⟨_, receipt.erased.2.1, (c.service run path).2 .finish,
      .inr ⟨b,bs,v,s,j,y,rows,out,xs,t,z,rfl,rfl,path,receipt,rfl⟩⟩

#print axioms delivered

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
