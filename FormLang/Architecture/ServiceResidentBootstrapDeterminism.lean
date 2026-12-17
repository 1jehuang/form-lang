import FormLang.Architecture.ServiceResidentBootstrapHistory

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
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}

/-- Frames determine publications from a common initial count and bank. -/
theorem same_history {n u es m t fs k w} (left : History n u es m t)
    (right : History n u fs k w) (eq : es.map Entry.frame = fs.map Entry.frame) :
    es = fs ∧ m = k ∧ t = w := by
  induction left generalizing fs k w with
  | nil => cases right <;> simp_all
  | cons step _ ih =>
    cases right with
    | nil => contradiction
    | cons other tail =>
      simp only [List.map_cons, List.cons.injEq] at eq
      obtain ⟨rfl, frames⟩ := eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (step.refines.trans other.refines.symm)
      obtain ⟨rfl, count, bank⟩ := ih tail frames
      exact ⟨rfl, count, bank⟩

theorem Run.replay (r : Run ram x ie st d irq q v h b s j y f rows out xs dst) :
    log rows xs = (Sys.KResident.deliver 0 h.accounts ((log rows xs).map Entry.frame)).1 := by
  obtain ⟨_, hist, _⟩ := r.history
  exact (same_history hist (Sys.KResident.deliver_history 0 h.accounts _)
    (Sys.KResident.deliver_frames 0 h.accounts _).symm).1

#print axioms same_history
#print axioms Run.replay
end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
