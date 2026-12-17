import FormLang.Architecture.ServiceResidentRoundtripTurn
import FormLang.Architecture.ServiceResidentRoundtripSafe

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
open ServiceResidentWipe
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}
variable {dst : Result} {ok : Bool} {z : Scrub.S}

private theorem refusedErased (a : Resume.Erased (.post (.scrub t z))) : Erased false t z := by
  obtain ⟨_, _, eq, data⟩ := a
  cases eq
  exact data

theorem Turn.safe (r : Turn ram origin h f u w irq p rows k m dst) :
    Safe ram origin h u w irq dst := by
  cases r with
  | broken failed =>
    unfold Write Notify.post at failed
    cases failed with
    | refused _ recovery => exact erased (recovery.cleanup irq)
  | quiet _ idle => exact idle
  | parked _ miss => exact miss
  | @stop _ _ _ t _ read ret =>
    obtain ⟨ans, a, _⟩ := read.result.2 ret
    have eq : decide (t.ax = 1) = ans := by rw [a.result]; cases ans <;> rfl
    rw [eq]
    exact erased a
  | declined _ read =>
    cases read with
    | abort _ bad => exact erased (bad.endAt irq)
  | served _ run last =>
    cases last with
    | drained _ ready => exact ready
    | exhausted =>
      obtain ⟨_, _, io, _, _, _, _, _, _, _, _, ov, recov⟩ := run.path.ending
      exact refusedErased (Circulate.teardown (io := io) ov recov false irq).2
    | refused => exact refusedErased run.path.ending.2

#print axioms Turn.safe

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
