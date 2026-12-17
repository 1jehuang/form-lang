import FormLang.Architecture.ServiceResidentCirculateChain
import FormLang.Architecture.ServiceResidentCirculateFrame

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

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}

variable {rows : List Row} {row : Row} {out : End}

/-- The terminal miss delivers the actual NEXT input after all recorded rows. -/
theorem Chain.ready (p : Chain ram origin h f u w n s es first x io rows out)
    {i y dst} (ended : out = .next i y dst) :
    Notify.Start origin y (n + rows.length) ∧
    ∃ v, Advance.run 286 (start false v) = some (.caller ⟨0x11eb26,y⟩) ∧
      v.r 13 = 0 ∧ Scheduler.Frame v y := by
  induction p with
  | done boundary _ vacant =>
    cases ended
    have b := boundary.vacant vacant
    refine ⟨⟨b.armed, b.ports, ⟨b.marker, b.live.seq⟩, vacant.regs.2.1, b.inactive⟩,
      _, ?_, vacant.zero, vacant.frame⟩
    simpa only [start, ite_eq_right Bool.false_ne_true, ite_eq_left vacant.zero] using vacant.path.path
  | full | refused => cases ended
  | more _ _ ih =>
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]
    exact ih ended

#print axioms Chain.ready

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
