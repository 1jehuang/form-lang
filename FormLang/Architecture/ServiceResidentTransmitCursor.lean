import FormLang.Architecture.ServiceResidentTransmitShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- The observation point v is the actual pre-send state. Loads are allowed
to change cache metadata; they cannot change any word or port operand. -/
structure Ready (v : XSt) (c : Core) : Prop where
  mem : c.base.m.mem = v.m.mem
  regs : c.base.r = v.r
  text : Text c.base.m.mem
  ports : Ports c.base
  small : v.r 5 < 16

/-- Only the operands needed by subsequent fields must remain live. -/
def Args (v : XSt) (c : Core) (pc : Nat) : Prop :=
  if pc ≤ 0x11e8ef then c.si = v.r 6 ∧ c.r8 = v.r 8
  else if pc = 0x11e91f then c.r8 = v.r 8
  else if pc = 0x11e9d0 then c.cx = 16*v.r 5 else True

structure Cursor (w : Field) (v : XSt) (c : Core) (k : Nat) : Prop extends Ready v c where
  pos : match w with
    | .nonce | .number => c.di = w.addr v+k ∧ c.si = v.r 6 ∧ c.r8 = v.r 8
    | .owner | .tag => c.si = v.r 6 ∧ c.r8 = v.r 8
    | .value => c.r8 = v.r 8
    | .epoch => c.si = w.addr v+k ∧ c.r8 = w.addr v+8 ∧ c.cx = 16*v.r 5
    | .fuel => c.si = w.addr v+k ∧ c.di = w.addr v+8

def init (w : Field) (v : XSt) (c : Core) : Core :=
  match w with
  | .nonce | .number => {c with di := w.addr v}
  | .epoch => {c with cx := 16*v.r 5, si := w.addr v, r8 := w.addr v+8}
  | .fuel => {c with si := w.addr v, di := w.addr v+8}
  | _ => c

/-- Account for the cache effect of a load from the pre-increment address. -/
def wrote (w : Field) (c : Core) (b : UInt8) : Core :=
  let a := {c with sent := c.sent ++ [b]}
  match w with
  | .nonce | .number => {a with base := touch c.base c.di, di := c.di+1}
  | .epoch | .fuel => {a with base := touch c.base c.si, si := c.si+1}
  | _ => a

def symbol (w : Field) (v : XSt) (k : Nat) := ((w.bytes v)[k]?).getD 0

#print axioms wrote
#print axioms Cursor

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
