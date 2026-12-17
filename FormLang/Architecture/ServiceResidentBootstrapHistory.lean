import FormLang.Architecture.ServiceResidentBootstrapRun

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

/-- Replay from the decoded header, including publications whose replies failed. -/
theorem Run.history (r : Run ram x ie st d irq q v h b s j y f rows out xs dst) :
    ∃ t : Bank, History 0 (Sys.KResident.bank h.accounts) (log rows xs) (log rows xs).length t ∧
      ∀ p, dst = .next p → p.count = (log rows xs).length ∧ ∀ i, i < 16 → p.bank i = t i := by
  cases r.rest with
  | drained debit same later =>
    obtain ⟨t, tail, final⟩ := later.history same
    refine ⟨t, ?_⟩
    simpa only [log, List.length_append, List.length_map] using And.intro (debit.append tail) final
  | refused =>
    obtain ⟨_, hist, _⟩ := r.first.path.debits
    have owned := fun e he => (Roundtrip.enabled r.first e he).1
    obtain ⟨t, replay, _⟩ := Roundtrip.rebase hist owned
      (fun i hi => Repeat.account 15 0 (Sys.KResident.bank h.accounts) (p := i) hi)
    refine ⟨t, ?_, fun _ eq => nomatch eq⟩
    simpa [log, records] using replay

#print axioms Run.history
end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
