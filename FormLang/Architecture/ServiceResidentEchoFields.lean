import FormLang.Architecture.ServiceResidentEchoCharge

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- The three compare boundaries. Serial and owner enter the same bounded
reader with different count, spill PC and destination. -/
inductive Field where
  | nonce | number | owner
  deriving DecidableEq, Repr

def Field.reader : Field → Reader
  | .nonce => .nonce | _ => .sub

def Field.size : Field → Nat
  | .owner => 1 | _ => 8

def Field.addr : Field → Nat
  | .nonce => 0x11afd0 | .number => 0x11afd8 | .owner => 0x11afcb

def Field.start : Field → Nat
  | .nonce => 0x11ea31 | .number => 0x11eaa6 | .owner => 0x11eacc

def Field.ret : Field → Nat
  | .nonce => 0 | .number => 0x11eab2 | .owner => 0x11eadd

def Field.test : Field → Nat
  | .nonce => 0x11ea94 | .number => 0x11eaba | .owner => 0x11eae5

def Field.next : Field → Nat
  | .nonce => 0x11eaa6 | .number => 0x11eacc | .owner => 0x11eaf0

def Field.setup : Field → Nat
  | .nonce => 2 | .number => 11 | .owner => 12

def Field.back (w : Field) (ok : Bool) := if w = .nonce then 0 else if ok then 8 else 7

def Field.tests (w : Field) := if w = .owner then 2 else 3

def Field.cost (w : Field) (ok : Bool) (n : Nat) :=
  w.setup + n + w.back ok + (if ok then w.tests else 0)

def Field.want (w : Field) (c : Core) : List UInt8 := match w with
  | .nonce => Sys.KResident.putLE 8 (c.base.m.mem 0x11b408)
  | .number => Sys.KResident.putLE 8 (c.base.m.mem 0x11b400)
  | .owner => [c.bp.toUInt8]

structure Ready (c : Core) : Prop where
  text : Text c.base.m.mem
  sp : c.sp = 0x11af90
  bp : c.bp < 16
  port : c.r12 = 0x3f8

def Args (w : Field) (c : Core) := w = .number → c.di = 0x11afd8

/-- The pushed return PC and both real saves remain in the local frame
when control returns. No fresh memory is installed. -/
def Field.spill (w : Field) (c : Core) :=
  Issue.put (Issue.put (Issue.put c.base 0x11af88 w.ret) 0x11af78 c.r12) 0x11af70 c.bp

def Field.beginRead (w : Field) (c : Core) : Core :=
  if w = .nonce then {c with di := 0x11afd0, si := 0x11afd8}
  else {c with base := w.spill c, sp := 0x11af60, bp := w.addr, si := 0,
               di := w.addr, r12 := w.addr+w.size}

def Field.moved (w : Field) (c : Core) (bs : List UInt8) := w.reader.move (w.beginRead c) bs

def restored (x : XSt) := touch (touch (touch x 0x11af70) 0x11af78) 0x11af88

def Field.returned (w : Field) (c : Core) (bs : List UInt8) : Core :=
  if w = .nonce then w.moved c bs
  else {c with base := restored (w.moved c bs).base, si := 0, di := w.addr}

def Field.compared (w : Field) (x : XSt) : XSt := match w with
  | .nonce => touch (touch x 0x11b408) 0x11afd0
  | .number => touch (touch x 0x11b400) 0x11afd8
  | .owner => touch x 0x11afcb

def Field.finish (w : Field) (c : Core) (bs : List UInt8) (ok : Bool) : Core :=
  let b := w.returned c bs
  if ok then {b with base := w.compared b.base} else b

def Field.exitPC (w : Field) (c : Core) (bs : List UInt8) (ok : Bool) : Nat :=
  if ok ∧ bs = w.want c then w.next else 0x11e77c

/-- A match reaches the six mask instructions. The 16-bit AND only changes
the low halfword and the branch is based on that halfword alone. -/
def cleared (c : Core) : Core := {c with mask := update c.mask (complement (sh c.bp))}

def destination (m : Nat) := if m%2^16 = 0 then 0x11eb05 else 0x11e541

#print axioms Ready
#print axioms Field.moved
#print axioms Field.finish
#print axioms Field.exitPC
#print axioms destination

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
