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

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}

private theorem rebaseStep {x y z : Bank} {frame : Frame} {r}
    (step : Sys.KServiceSession.Step x frame r y) (owned : frame.owner < 16)
    (same : ∀ i, i < 16 → x i = z i) :
    ∃ a : Bank, Sys.KServiceSession.Step z frame r a ∧ ∀ i, i < 16 → y i = a i := by
  cases step with
  | malformed bad => exact ⟨_, .malformed bad, same⟩
  | @decoded q result ok call =>
    have bound : q.owner < 16 := (Frame.bounds ok).1.symm ▸ owned
    rw [same _ bound] at call
    refine ⟨_, .decoded ok call, fun i hi => ?_⟩
    simp only [Sys.KTrace.update, same i hi]

/-- Replay preserves every recorded owner account without constraining the bank tail. -/
theorem rebase {es : List Entry} {x y z : Bank} (hist : History n x es m y)
    (owned : ∀ e ∈ es, e.frame.owner < 16) (same : ∀ i, i < 16 → x i = z i) :
    ∃ a : Bank, History n z es m a ∧ ∀ i, i < 16 → y i = a i := by
  induction hist generalizing z with
  | nil => exact ⟨_, .nil _ _, same⟩
  | @cons n s frame r t es m u step tail ih =>
    have bound : frame.owner < 16 := owned _ List.mem_cons_self
    obtain ⟨a, replay, agree⟩ := rebaseStep step bound same
    obtain ⟨b, rest, final⟩ := ih (fun e he => owned e (List.mem_cons_of_mem _ he)) agree
    refine ⟨b, ?_, final⟩
    rw [agree _ bound]
    exact .cons replay rest

#print axioms rebase
end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
