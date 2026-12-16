import FormLang.Architecture.ServiceResidentGateDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
/-- A branch consumes its own decoded displacement. Loads and the indexed
store use the live registers, not a logical owner argument. Widths and
cache touches are explicit. Only the CF and ZF observations used by this
block matter. Instruction fetch translation is outside this projection. -/
def lookup (x : XSt) := (0x600200 + 8 * x.r 0) % 2^64
def target (x : XSt) := (0x600000 + 8 * x.r 2) % 2^64

def cmp (x : XSt) (a b : Nat) : XSt :=
  { x with cf := decide (a < b), zf := decide (a = b) }

def act (op : Op) (k : Nat) (s : S) : S :=
  let x := s.cpu
  let p := s.pc + k
  match op with
  | .found => ⟨p, cmp x (x.r 0 % 2^64) 1⟩
  | .jne d => ⟨if x.zf then p else p + d, x⟩
  | .cursor => ⟨p, (touch x 0x6001e0).set 0 (x.m.mem 0x6001e0 % 2^64)⟩
  | .offset => ⟨p, x.set 5 ((x.r 0 + 2^64 - 64) % 2^64)⟩
  | .range => ⟨p, cmp x (x.r 5) 63⟩
  | .ja d => ⟨if x.cf || x.zf then p else p + d, x⟩
  | .copy => ⟨p, x.set 9 (x.r 0)⟩
  | .align =>
    let a := x.r 9 % 2^32 % 4
    ⟨p, { x.set 9 a with zf := decide (a = 0), cf := false }⟩
  | .divide =>
    let a := x.r 5 / 4
    ⟨p, { x.set 5 a with cf := (x.r 5).testBit 1, zf := decide (a = 0) }⟩
  | .mask => ⟨p, x.set 2 (x.r 13 % 2^16)⟩
  | .bit => ⟨p, { x with cf := (x.r 2).testBit (x.r 5 % 32) }⟩
  | .jae d => ⟨if x.cf then p else p + d, x⟩
  | .index => ⟨p, x.set 2 ((x.r 0 + 64) % 2^64)⟩
  | .flag => ⟨p, cmp (touch x (lookup x)) (x.m.mem (lookup x) % 2^64) 1⟩
  | .clear => ⟨p, (touch x (target x)).setM (target x) 0⟩

/-- Proof obligation on a reached instruction, not an executable check. -/
def Access (x : XSt) (a : Nat) (write : Bool) :=
  0x600400 ≤ a ∧ a < 0x600600 ∧ a % 32 = 0 ∧ Hit x.m a write

def Permit (x : XSt) : Op → Prop
  | .cursor => Hit x.m 0x6001e0 false
  | .flag => Access x (lookup x) false
  | .clear => Access x (target x) true
  | _ => True

#print axioms act
#print axioms Permit

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
