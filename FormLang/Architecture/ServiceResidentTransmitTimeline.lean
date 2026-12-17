import FormLang.Architecture.ServiceResidentTransmitPrice
import FormLang.Architecture.ServiceResidentTransmitOrdered

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open Sys.KResident (Header State Batch play)

/-- The entries in occurrence order, including the empty stop suffix. -/
def entries : State → List Batch → List Entry
  | _, [] => []
  | s, b::bs => (play s b).entries ++ entries (play s b).after bs

/-- A partition of the actual device schedule. Skip accounts for startup,
intakes, NEXT markers and STOP. Each matched exchange includes the receive
that follows the response. -/
inductive Layout (nonce : Nat) : List Traffic.Op → List Entry → Prop where
  | stop (tail) : Layout nonce tail []
  | skip (pre) {ops es} : Layout nonce ops es → Layout nonce (pre ++ ops) es
  | row (e : Entry) {ops es} : Layout nonce ops es → Layout nonce
      (Traffic.send (e.bytes nonce) ++ (Traffic.receive (e.ack nonce) ++ ops)) (e::es)

structure Slot where
  before : List Traffic.Op
  first : Nat
  afterTX : Nat
  afterACK : Nat

def Slot.out (a : Slot) := Traffic.stream true a.before

def Slot.cost (a : Slot) := 8*(a.afterTX-a.first)+209

def Slot.ops (a : Slot) (nonce : Nat) (e : Entry) :=
  a.before ++ Traffic.send (e.bytes nonce) ++ Traffic.receive (e.ack nonce)

/-- All three absolute cursors are justified by the one stream, not by
independent success or first-ready assumptions for individual fields. -/
structure Slot.Valid (a : Slot) (nonce : Nat) (st : Status) (j : Nat)
    (ops : List Traffic.Op) (e : Entry) : Prop where
  pre : Traffic.Walk st 0 a.before a.first true a.before
  tx : Traffic.Walk st a.first (Traffic.send (e.bytes nonce)) a.afterTX true
    (Traffic.send (e.bytes nonce))
  ack : Traffic.Walk st a.afterTX (Traffic.receive (e.ack nonce)) a.afterACK true
    (Traffic.receive (e.ack nonce))
  post : ∃ rest, ops = a.ops nonce e ++ rest ∧ Traffic.Walk st a.afterACK rest j true rest

/-- A chronological list, never a lookup by owner. -/
inductive Timed (nonce : Nat) (st : Status) (j : Nat) (ops : List Traffic.Op) :
    Nat → List Entry → List Slot → Prop where
  | nil {i} : i ≤ j → Timed nonce st j ops i [] []
  | cons {i} {a : Slot} {e es as'} : i ≤ a.first → Slot.Valid a nonce st j ops e →
    Timed nonce st j ops a.afterACK es as' → Timed nonce st j ops i (e::es) (a::as')

#print axioms entries
#print axioms Slot.Valid
#print axioms Timed

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
