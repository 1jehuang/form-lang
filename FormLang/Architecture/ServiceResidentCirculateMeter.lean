import FormLang.Architecture.ServiceResidentCirculateChain
import FormLang.Architecture.ServiceResidentCirculateTimer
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
variable {dst : Channels}

/-- Only accepted work contributes to the fixed resident counter at NEXT. -/
theorem Chain.timer (p : Chain ram origin h f u w n s es first x io rows (.next j y dst)) :
    counter y = counter x + (es.filterMap ServiceResidentCalls.work).length ∧
    counter y ≤ n + es.length := by
  generalize eq : End.next j y dst = out at p
  induction p with
  | done b _ v =>
    cases eq
    exact ⟨v.frame.count, (b.vacant v).metered⟩
  | full => contradiction
  | refused => contradiction
  | @more n s e es first x io c sel a k z rest out step _ ih =>
    obtain ⟨paid, bound⟩ := ih eq
    have pre := step.before.picked step.scan.pick
    have charge : counter (Echo.machine z) = counter sel +
        (ServiceResidentCalls.work e).toList.length :=
      (accepted_timer step.job step.exchange pre.armed.toAnchor pre.metered).1
    have same : counter sel = counter x := step.scan.pick.frame.count
    constructor
    · rw [paid, charge, same, Nat.add_assoc]
      cases hw : ServiceResidentCalls.work e <;> simp [hw, Nat.add_comm]
    · rw [List.length_cons, Nat.add_comm es.length, ← Nat.add_assoc]
      exact bound

#print axioms Chain.timer
end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
