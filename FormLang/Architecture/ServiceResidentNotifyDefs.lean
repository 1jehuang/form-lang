import FormLang.Architecture.ServiceResidentAdvance

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
/-- The literal is in the first PT_LOAD, not in the packet code window. -/
def Marker (m : Prime.Mem) : Prop :=
  ServiceLoader.block (Prime.image m) 0x1007d3 4 = "NEXT".toUTF8.toList

structure Content (m : Prime.Mem) (n : Nat) : Prop where
  magic : Marker m
  number : m 0x11b400 = n

def payload (n : Nat) := "NEXT".toUTF8.toList ++ putLE 8 n

/-- The first loop uses EBX and R12D, not immediate port numbers. -/
structure Ready (c : Core) : Prop where
  code : Code c.base.m.mem
  bx : c.bx = 0x3fd
  tx : c.r12 = 0x3f8

inductive Op where
  | banner | cmpBanner | status3 | data12 | lea
  | common (op : Done.Op)
  deriving Repr, DecidableEq

inductive Field where | banner | count deriving Repr, DecidableEq

def Field.bytes : Field → Nat → List UInt8
  | .banner, _ => "NEXT".toUTF8.toList
  | .count, n => putLE 8 n

def Field.base : Field → Nat
  | .banner => 0x1007d3
  | .count => 0x11b400

def Field.size : Field → Nat
  | .banner => 4
  | .count => 8

def Field.start : Field → Nat
  | .banner => 0x11eb26
  | .count => 0x11ebc5

def Field.beginPC : Field → Nat
  | .banner => 0x11eb2b
  | .count => 0x11ebca

def Field.poll : Field → Nat
  | .banner => 0x11eb45
  | .count => 0x11ebe5

def Field.emit : Field → Nat
  | .banner => 0x11ebac
  | .count => 0x11ec19

def Field.next : Field → Nat
  | .banner => 0x11ebc5
  | .count => 0x11ec30

def Field.afterTest : Field → Nat
  | .banner => 0x11eb3c
  | .count => 0x11ebdc

def Field.afterByte (w : Field) (k : Nat) := if k+1 = w.size then w.next else w.beginPC

def init (c : Core) (w : Field) := {c with si := w.base}

/-- Repack the reached controller CPU, including its real cursors. -/
def entry (x : XSt) (i r : Nat) (out : List UInt8) : S :=
  {Refusal.entry x i r out with pc := 0x11eb26}

theorem entry_cpu (x : XSt) (i r : Nat) (out : List UInt8) :
    machine (entry x i r out) = x := Refusal.entry_cpu x i r out

/-- Through the first mask-reader PC on success or the common epilogue
on failure. Includes the count pointer iff the four magic bytes left. -/
def bill (st : Status) (i j : Nat) (ok : Bool) (n : Nat) :=
  8*(j-i) + 6*n + (if 4 ≤ n then 1 else 0) +
    (if ok then 4 else if st (j-1) &&& 0x1e = 0 then 3 else 0)

#print axioms entry_cpu
#print axioms Marker
#print axioms Ready
#print axioms bill

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
