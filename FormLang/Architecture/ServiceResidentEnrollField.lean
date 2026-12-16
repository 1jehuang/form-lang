import FormLang.Architecture.ServiceResidentEnrollRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResidentPacked (store write)

/-- Data-port transfer and the post-transfer back edge. -/
def Field.done : Field → Nat
  | .mask => 0x11e2b6 | .epoch => 0x11e35f | .fuel => 0x11e30d
  | .ready => 0x11e3ad | .echo => 0x11e3f4

def Field.length : Field → Nat
  | .mask | .epoch => 7
  | .fuel | .ready | .echo => 6

def Field.addr (q : Field) (c : Core) :=
  match q with
  | .mask => c.di
  | .fuel => c.r11
  | _ => c.r8

/-- The remaining part of a single linked field, including the next byte. -/
def Field.Span (q : Field) (c : Core) (n : Nat) : Prop :=
  match q with
  | .mask => c.sp = 0x11af90 ∧ 0x11afcc ≤ c.di ∧ c.di+n = 0x11afce
  | .epoch => 0x11b800 ≤ c.r8 ∧ c.r8+n = c.r10 ∧ c.r10 ≤ 0x11b900
  | .fuel => 0x11b800 ≤ c.r11 ∧ c.r11+n = c.bp ∧ c.bp ≤ 0x11b900
  | .ready => 0x1007c8 ≤ c.r8 ∧ c.r8+n = 0x1007cd
  | .echo => 0x11b408 ≤ c.r8 ∧ c.r8+n = 0x11b410

def Field.move (q : Field) (c : Core) (b : UInt8) : Core :=
  match q with
  | .mask => {c with di := c.di+1, rx := c.rx+1, base := store c.base c.di b}
  | .epoch => {c with r8 := c.r8+1, r11 := c.r10, rx := c.rx+1, base := store c.base c.r8 b}
  | .fuel => {c with r11 := c.r11+1, rx := c.rx+1, base := store c.base c.r11 b}
  | .ready | .echo => {c with r8 := c.r8+1, sent := c.sent ++ [b]}

def Field.copies (q : Field) (c : Core) : Bytes → Core
  | [] => c
  | b::bs => q.copies (q.move c b) bs

def Field.after (q : Field) (n : Nat) := if n = 1 then q.done else q.beginAt

def Field.data (q : Field) (c : Core) (d : Status) :=
  if q.tx then Prime.image c.base.m.mem (q.addr c) else d c.rx

def Field.ops (q : Field) (bs : Bytes) := if q.tx then Traffic.send bs else Traffic.receive bs

def Field.meter (q : Field) (st : Status) (i j : Nat) (ok : Bool) (n : Nat) :=
  (if ok then 8*(j-i) else q.refused st i j) + q.length*n

def Field.endAt (q : Field) (c : Core) (ok : Bool) := if ok then c else q.unwind c

def Field.target (q : Field) (ok : Bool) := if ok then q.done else 0x11e293

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
