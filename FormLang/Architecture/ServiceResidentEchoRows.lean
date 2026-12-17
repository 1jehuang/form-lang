import FormLang.Architecture.ServiceResidentEchoOrigin
import FormLang.Architecture.ServiceResidentEchoEnabled
import FormLang.Architecture.ServiceResidentEchoInput
import FormLang.Architecture.ServiceResidentEchoOrder

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open Transmit (Slot)

/-- Reply and ACK in one chronological slot. The ACK starts at the CPU,
status cursor and output prefix reached by the actual send. Its data come
from the receive tape shared by the whole schedule. -/
structure Receipt (ram : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce : Nat)
    (st d : Status) (j : Nat) (ops : List Traffic.Op) (x : XSt) (e : Entry) (a : Slot)
    (v : XSt) (bank : Sys.KService.Bank) (fs : List Sys.KServiceSession.Frame)
    (t : Transmit.S) (n : Nat) (z : S) : Prop where
  sent : Transmit.Sent ram f nonce st j ops x e a v bank fs t
  live : Enabled x e
  input : ServiceResident.Raw.Follows d 0 ops
  ack : Outcome (Transmit.machine t) st d a.afterTX (cursor a) t.sent a.afterACK
    (cursor a+17) true n z

/-- Each cost is the actual ACK path length for this occurrence. Do not
identify two rounds or counters just because the owners are equal. -/
inductive Rows (ram : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce : Nat)
    (st d : Status) (j : Nat) (ops : List Traffic.Op) :
    List Entry → List XSt → List Slot → List Nat → Prop where
  | nil : Rows ram f nonce st d j ops [] [] [] []
  | cons {x e a v bank fs t n z es xs slots ns} :
      Receipt ram f nonce st d j ops x e a v bank fs t n z →
      Rows ram f nonce st d j ops es xs slots ns →
      Rows ram f nonce st d j ops (e::es) (x::xs) (a::slots) (n::ns)

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
