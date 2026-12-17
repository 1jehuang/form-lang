import FormLang.Architecture.ServiceResidentStageInput

/-! The controller fragment at the successful payment edge. Decode only the
x86-64 forms used here, including their REX, ModRM and SIB bytes. Fetch is
from the linked file. As at `ServicePilotCallerFrame`, project successful,
uninterrupted identity memory accesses, not caches, A/D updates, instruction
translation, faults, or other cores. The argument, spill and CALL stores all
use the *same* XSt memory. Only CF, ZF and DF are represented. -/
namespace FormLang.Architecture.ServiceResidentStage
open Backend.X64 ServiceResidentWitnessElf

private def bytes : ByteArray := ⟨#[
  0x45,0x85,0xd2, 0x74,0x18, 0x31,0xc0,
  0x0f,0xb6,0x54,0x01,0x0c, 0x48,0x89,0x14,0xc5,0,0xb9,0x11,0,
  0x48,0x83,0xc0,1, 0x49,0x39,0xc3, 0x75,0xea,
  0x41,0xba,0,0xb9,0x11,0, 0x0f,0xb6,0x79,9, 0x4c,0x89,0xda, 0x4c,0x89,0xd9,
  0x49,0xc1,0xea,3, 0x4c,0x89,0x4c,0x24,0x28, 0x4c,0x89,0xd6,
  0x44,0x88,0x44,0x24,0x27, 0x4c,0x89,0x54,0x24,0x18, 0xe8,0xfc,0x1c,0xfe,0xff]⟩

private theorem code : resident.extract 0x186cb 0x18713 = bytes := by
  apply beq_iff_eq.mp
  rw [checked_slice]
  decide +kernel

/-- Locate the checked span in the controller PT_LOAD, not a free-standing
copy of the sequence. The displacement also passes the image CALL checker. -/
theorem linked : ServiceResidentPages.field resident 2 4 = 0x18000 ∧
    ServiceResidentPages.field resident 2 12 + (0x186cb - 0x18000) = 0x11e6cb ∧
    0x18713 - 0x18000 ≤ ServiceResidentPages.field resident 2 16 ∧
    ServiceResidentImage.target resident 0x11e70e = some 0x10040f := by
  refine ⟨?_,?_,?_,(ServiceResidentImage.call resident_image (by simp [ServiceResidentImage.calls])).1⟩
  all_goals simp only [ServiceResidentPages.field,residentView.le]; decide +kernel

inductive Addr where
  | offset (base d : Nat)
  | indexed (base index d : Nat)
  | scaled (index d : Nat)

def Addr.eval (x : XSt) : Addr → Nat
  | .offset r d => (x.r r + d) % W64
  | .indexed r i d => (x.r r + x.r i + d) % W64
  | .scaled i d => (8*x.r i + d) % W64

inductive Op where
  | test32 (r : Nat)
  | branch (z : Bool) (target : Nat)
  | zero (r : Nat)
  | movzx (rd : Nat) (a : Addr)
  | store64 (a : Addr) (rs : Nat)
  | store8 (a : Addr) (rs : Nat)
  | add1 (r : Nat)
  | cmp (a b : Nat)
  | imm32 (rd v : Nat)
  | mov (rd rs : Nat)
  | shr3 (r : Nat)
  | call (target : Nat)

private def little (a b c d : Nat) := a + 256*(b + 256*(c + 256*d))

private def relative (next d modulus : Nat) :=
  if d < modulus/2 then next+d else next+d-modulus

/-- Fixed addressing forms. disp8/disp32 on the accepted data operands
are positive. On branches and CALL, resolve the signed displacement from
the end of the instruction. The second result is always fall-through RIP. -/
private def decode (pc : Nat) : List Nat → Option (Op × Nat)
  | 0x45::0x85::0xd2::_ => some (.test32 10, pc+3)
  | 0x74::d::_ => some (.branch true (relative (pc+2) d 256), pc+2)
  | 0x31::0xc0::_ => some (.zero 0, pc+2)
  | 0x0f::0xb6::0x54::0x01::0x0c::_ => some (.movzx 2 (.indexed 1 0 12), pc+5)
  | 0x48::0x89::0x14::0xc5::a::b::c::0::_ => some (.store64 (.scaled 0 (little a b c 0)) 2, pc+8)
  | 0x48::0x83::0xc0::1::_ => some (.add1 0, pc+4)
  | 0x49::0x39::0xc3::_ => some (.cmp 11 0, pc+3)
  | 0x75::d::_ => some (.branch false (relative (pc+2) d 256), pc+2)
  | 0x41::0xba::a::b::c::d::_ => some (.imm32 10 (little a b c d), pc+6)
  | 0x0f::0xb6::0x79::9::_ => some (.movzx 7 (.offset 1 9), pc+4)
  | 0x4c::0x89::0xda::_ => some (.mov 2 11, pc+3)
  | 0x4c::0x89::0xd9::_ => some (.mov 1 11, pc+3)
  | 0x49::0xc1::0xea::3::_ => some (.shr3 10, pc+4)
  | 0x4c::0x89::0x4c::0x24::0x28::_ => some (.store64 (.offset RSP 40) 9, pc+5)
  | 0x4c::0x89::0xd6::_ => some (.mov 6 10, pc+3)
  | 0x44::0x88::0x44::0x24::0x27::_ => some (.store8 (.offset RSP 39) 8, pc+5)
  | 0x4c::0x89::0x54::0x24::0x18::_ => some (.store64 (.offset RSP 24) 10, pc+5)
  | 0xe8::a::b::c::d::_ => some (.call (relative (pc+5) (little a b c d) (2^32)), pc+5)
  | _ => none

/-- The linked trace and the live controller use one decoder. The longest
staging instruction, the scaled qword store, occupies eight bytes. -/
def decodeWindow (pc : Nat) (window : List UInt8) : Option (Op × Nat) :=
  decode pc (window.map UInt8.toNat)

def fetch (pc : Nat) : Option (Op × Nat) :=
  if 0x11e6cb ≤ pc then
    decodeWindow pc (((resident.extract 0x186cb 0x18713).data.toList.drop (pc-0x11e6cb)).take 8)
  else none

structure Sites : Prop where
  test : fetch 0x11e6cb = some (.test32 10, 0x11e6ce)
  skip : fetch 0x11e6ce = some (.branch true 0x11e6e8, 0x11e6d0)
  init : fetch 0x11e6d0 = some (.zero 0, 0x11e6d2)
  read : fetch 0x11e6d2 = some (.movzx 2 (.indexed 1 0 12), 0x11e6d7)
  write : fetch 0x11e6d7 = some (.store64 (.scaled 0 0x11b900) 2, 0x11e6df)
  inc : fetch 0x11e6df = some (.add1 0, 0x11e6e3)
  cmp : fetch 0x11e6e3 = some (.cmp 11 0, 0x11e6e6)
  back : fetch 0x11e6e6 = some (.branch false 0x11e6d2, 0x11e6e8)
  base : fetch 0x11e6e8 = some (.imm32 10 0x11b900, 0x11e6ee)
  arg : fetch 0x11e6ee = some (.movzx 7 (.offset 1 9), 0x11e6f2)
  len : fetch 0x11e6f2 = some (.mov 2 11, 0x11e6f5)
  gas : fetch 0x11e6f5 = some (.mov 1 11, 0x11e6f8)
  shr : fetch 0x11e6f8 = some (.shr3 10, 0x11e6fc)
  save9 : fetch 0x11e6fc = some (.store64 (.offset RSP 40) 9, 0x11e701)
  ptr : fetch 0x11e701 = some (.mov 6 10, 0x11e704)
  save8 : fetch 0x11e704 = some (.store8 (.offset RSP 39) 8, 0x11e709)
  save10 : fetch 0x11e709 = some (.store64 (.offset RSP 24) 10, 0x11e70e)
  call : fetch 0x11e70e = some (.call 0x10040f, 0x11e713)

theorem sites : Sites := by
  constructor <;> rw [fetch,code] <;> rfl

def Op.rip (x : XSt) (fall : Nat) : Op → Nat
  | .branch z target => if x.zf = z then target else fall
  | .call target => target
  | _ => fall

/-- Aligned qwords and a single packed-byte spill. Only the CALL uses
subtraction on addresses, with RSP room proved at the call site. -/
def Op.exec (x : XSt) (fall : Nat) : Op → XSt
  | .test32 r => { x with cf := false, zf := decide (x.r r % 2^32 = 0) }
  | .branch .. => x
  | .zero r => exec1 (.zero r) x
  | .movzx rd a => x.set rd (Scrub.Low.byte x (a.eval x))
  | .store64 a rs => x.setM (a.eval x) (x.r rs % W64)
  | .store8 a rs =>
    let p := a.eval x
    x.setM (cell p) (Isa.putB (x.m.mem (cell p)) (p%8) 1 (x.r rs))
  | .add1 r =>
    let v := (x.r r + 1) % W64
    { x.set r v with cf := decide (W64 ≤ x.r r + 1), zf := decide (v = 0) }
  | .cmp a b => { x with cf := decide (x.r a < x.r b), zf := decide (x.r a = x.r b) }
  | .imm32 rd v => exec1 (.movI rd v) x
  | .mov rd rs => exec1 (.movR rd rs) x
  | .shr3 r => { x.set r (x.r r / 8) with cf := decide (x.r r / 4 % 2 = 1), zf := decide (x.r r / 8 = 0) }
  | .call _ => (x.set RSP (x.r RSP - 8)).setM (x.r RSP - 8) fall

inductive Trace : Nat → XSt → Nat → XSt → Nat → Prop where
  | done {p x} : Trace p x p x 0
  | step {p x op fall p' endPC y n} : fetch p = some (op,fall) → op.rip x fall = p' →
      Trace p' (op.exec x fall) endPC y n → Trace p x endPC y (n+1)

variable {p p' k n m : Nat} {x y z : XSt}

theorem Trace.trans (h : Trace p x k y n) (g : Trace k y p' z m) : Trace p x p' z (n+m) := by
  induction h with
  | done => simpa using g
  | step f j _ ih => rw [Nat.add_right_comm]; exact .step f j (ih g)

/-- The controller decoder stops at guest entry. Thus even a trace of an
unspecified length cannot choose a different handoff or number of steps. -/
theorem Trace.unique (h : Trace p x 0x10040f y n) (g : Trace p x 0x10040f z m) : y = z ∧ n = m := by
  have stop : fetch 0x10040f = none := rfl
  generalize he : 0x10040f = dest at h g
  induction h generalizing m with
  | done =>
    cases g with
    | done => exact ⟨rfl,rfl⟩
    | step f => rw [← he,stop] at f; contradiction
  | step f j _ ih =>
    cases g with
    | done => rw [← he,stop] at f; contradiction
    | step f' j' tail =>
      rw [f] at f'; cases f'; rw [j] at j'; cases j'
      obtain ⟨eq,rfl⟩ := ih he tail
      exact ⟨eq,rfl⟩

#print axioms sites
end FormLang.Architecture.ServiceResidentStage
