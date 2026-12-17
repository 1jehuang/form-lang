import FormLang.Architecture.ServiceResidentRoundtripSession
import FormLang.Architecture.ServiceResidentRoundtripArrive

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
variable {xs ys : List Leg} {a : Leg}

theorem Turn.timer (r : Turn ram origin h f u w irq p rows k m dst)
    (ready : Ready ram origin h p) (e : dst = .next q) :
    counter q.cpu = counter p.cpu + ((rows.map Row.entry).filterMap ServiceResidentCalls.work).length := by
  cases r with
  | served input run finish =>
    cases finish with
    | drained _ _ =>
      cases e
      rw [run.path.prefix.1, run.path.volume.2.1 _ _ _ rfl, List.take_length]
      have timer := run.path.timer.1
      rw [run.loaded.timer, (input.start ready).2.2] at timer
      exact timer
    | _ => contradiction
  | _ => contradiction

theorem Session.timer (r : Session ram origin h f u w irq p xs dst) (e : dst = .next q) :
    counter q.cpu = counter p.cpu + ((records xs).filterMap ServiceResidentCalls.work).length := by
  induction r with
  | nil _ => cases e; rfl
  | last _ _ stop => subst e; exact False.elim stop
  | more ready turn _ ih =>
    rw [ih e, turn.timer ready rfl, Nat.add_assoc]
    simp only [records, List.flatMap_cons, Leg.entries, List.filterMap_append, List.length_append]

#print axioms Turn.timer
#print axioms Session.timer

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
