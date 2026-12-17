import FormLang.Architecture.ServiceResidentRoundtripTurn
import FormLang.Architecture.ServiceResidentRoundtripProgress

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
/-- One occurrence, not keyed by owner. Account slots may be selected
again in any later batch. The input and output retain their absolute
positions on the common status, data and interrupt streams. -/
structure Leg where
  start : Port
  rows : List Row
  work : Nat
  mask : Nat
  result : Result

def Leg.cost (a : Leg) := a.work + a.mask

def Leg.entries (a : Leg) := a.rows.map Row.entry

def records (xs : List Leg) := xs.flatMap Leg.entries

def Final : Result → Prop
  | .next _ => False
  | _ => True

/-- A prefix ends either at a live NEXT instruction or with the last
attempt. There is no transition out of a halted reader, a permanent
wait, or a wiped exit. Drivers are parameters of the entire trace. -/
inductive Session (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header) (f : Controller.Inputs)
    (u w : Status) (irq : Mask.Supply) : Port → List Leg → Result → Prop where
  | nil {p} (ready : Ready ram origin h p) : Session ram origin h f u w irq p [] (.next p)
  | last {p rows k m dst} (ready : Ready ram origin h p)
      (turn : Turn ram origin h f u w irq p rows k m dst) (stop : Final dst) :
      Session ram origin h f u w irq p [⟨p,rows,k,m,dst⟩] dst
  | more {p rows k m q xs dst} (ready : Ready ram origin h p)
      (turn : Turn ram origin h f u w irq p rows k m (.next q))
      (rest : Session ram origin h f u w irq q xs dst) :
      Session ram origin h f u w irq p (⟨p,rows,k,m,.next q⟩::xs) dst

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}
variable {dst : Result} {ok : Bool} {z : Scrub.S}
variable {xs ys : List Leg} {a : Leg}

theorem Session.start (r : Session ram origin h f u w irq p xs dst) : Ready ram origin h p := by
  cases r <;> assumption

theorem Turn.advance (r : Turn ram origin h f u w irq p rows k m dst) (last : dst = .next q) :
    Ready ram origin h q ∧ 1 ≤ rows.length ∧ q.count = p.count + rows.length := by
  cases r with
  | served _ run finish =>
    cases finish with
    | drained _ ready =>
      cases last
      exact ⟨ready,(progress run rfl).1,rfl⟩
    | _ => contradiction
  | _ => contradiction

#print axioms Leg
#print axioms Session
#print axioms Session.start
#print axioms Turn.advance

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
