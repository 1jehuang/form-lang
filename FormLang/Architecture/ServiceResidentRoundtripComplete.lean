import FormLang.Architecture.ServiceResidentRoundtripTurn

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
variable {p : Port} {t : S} {u w : Status} {irq : Mask.Supply}
variable {k m : Nat} {rows : List Row} {dst : Result} {z : Scrub.S}

/-- A successful resident turn reports the current serial and consumes a zero mask. -/
theorem Turn.success (r : Turn ram origin h f u w irq p rows k m dst)
    (e : dst = .exit true t z) :
    rows = [] ∧ t.sent = p.io.sent ++ Notify.payload p.count ++ Sys.KResident.done p.count ∧
    t.rx = p.io.rx + 2 ∧ Mask.pair w (Notify.entry p.cpu p.io.reads p.io.rx p.io.sent) = 0 ∧
    217 ≤ m := by
  cases r with
  | served _ _ last => cases last <;> cases e
  | stop sent read ret =>
    injection e with flag base
    subst t
    have ax := of_decide_eq_true flag
    obtain ⟨ok, finish, result⟩ := read.result.2 ret
    have yes : ok = true := by
      have eq := finish.result.symm.trans ax
      cases ok with
      | false => exact absurd eq (by decide)
      | true => rfl
    obtain ⟨out, zero, rx⟩ := result yes
    cases sent with
    | sent write =>
      have full := ((Notify.bound write.walk).1 rfl).1
      refine ⟨rfl, ?_, rx.trans (congrArg (· + 2) write.rx), ?_, read.bound.2.1 ret ax⟩
      · rw [out, write.sent, full]
        simp [Traffic.send, List.map_map, Function.comp_def, Traffic.Op.byte]
      · unfold Mask.pair at zero
        rw [write.rx] at zero
        exact zero
  | _ => cases e

#print axioms Turn.success

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
