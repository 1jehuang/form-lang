import Std

/-! Execution boundary of ordinary Form system procedures. Addresses and data are
64-bit, including frame and stack arithmetic. Memory is little endian and may
alias (even locals). It denotes the coherent data view of the executing core.
Instruction fetch, MMU permissions and asynchronous entry are separate layers.
The only modeled arithmetic trap in the procedure subset is #DE. -/
namespace FormLang.Machine.Proc

abbrev Word := UInt64
abbrev RAM := Word → UInt8

inductive Width where
  | b | half | d | q
  deriving Repr, DecidableEq, Inhabited

def Width.bytes : Width → Nat
  | .b => 1 | .half => 2 | .d => 4 | .q => 8

def readLE (m : RAM) (a : Word) : Nat → Word
  | 0 => 0
  | n+1 => (m a).toUInt64 ||| (readLE m (a+1) n <<< 8)

def writeLE (m : RAM) (a v : Word) : Nat → RAM
  | 0 => m
  | n+1 => writeLE (fun i => if i == a then v.toUInt8 else m i) (a+1) (v >>> 8) n

structure Frame where
  mem : RAM
  bp : Word
  sp : Word

def Frame.store (f : Frame) (a x : Word) (w : Width := .q) : Frame :=
  {f with mem := writeLE f.mem a x w.bytes}

def Frame.push (f : Frame) (x : Word) : Frame :=
  {(f.store (f.sp - 8) x) with sp := f.sp - 8}

def Frame.slot (f : Frame) (i : Nat) := f.bp - (8 * UInt64.ofNat (i+1))

def Frame.write (f : Frame) (i : Nat) (v : Word) : Frame := f.store (f.slot i) v

/-- The seven integer registers touched by ordinary procedures in addition to
RSP/RBP. Nonvolatile registers are not writable operands of any other form. -/
inductive Reg where
  | ax | di | si | dx | cx | r8 | r9
  deriving Repr, DecidableEq, Inhabited

abbrev Regs := Reg → Word

def args : List Reg := [.di,.si,.dx,.cx,.r8,.r9]

inductive Test where
  | eq | ne | lt | gt | le | ge
  deriving Repr, DecidableEq, Inhabited

def Test.holds (op : Test) (a b : Word) : Bool :=
  match op with
  | .eq => a == b | .ne => a != b
  | .lt => decide (a < b) | .gt => decide (a > b)
  | .le => decide (a ≤ b) | .ge => decide (a ≥ b)

inductive Op where
  | add | sub | wrap | mul | div | rem | band | bor | bxor | shl | shr
  deriving Repr, DecidableEq, Inhabited

def Op.apply (op : Op) (a b : Word) : Option Word :=
  match op with
  | .add => some (a + b)
  | .sub => some (if a < b then 0 else a - b)
  | .wrap => some (a - b)
  | .mul => some (a * b)
  | .div => if b == 0 then none else some (a / b)
  | .rem => if b == 0 then none else some (a % b)
  | .band => some (a &&& b)
  | .bor => some (a ||| b)
  | .bxor => some (a ^^^ b)
  | .shl => some (a <<< (b &&& 63))
  | .shr => some (a >>> (b &&& 63))

inductive Val where
  | slot (idx : Nat)
  | lit (x : Word)
  deriving Repr, DecidableEq, Inhabited

def Val.get (f : Frame) : Val → Word
  | .slot i => readLE f.mem (f.slot i) 8
  | .lit x => x

/-- Link-normal form. Jumps and data addresses have been resolved. Calls are
split at their real continuation, which may start by capturing the result.
An ordinary procedure has one enter and can have many returns. -/
inductive Stmt where
  | enter (arity slots : Nat)
  | assign (dst : Nat) (x : Val)
  | binary (dst : Nat) (op : Op) (x y : Val)
  | addr (dst address : Nat)
  | load (dst : Nat) (width : Width) (base : Val) (disp : Word)
  | store (width : Width) (base value : Val) (disp : Word)
  | jump (target : Nat)
  | branch (cond : Test) (x y : Val) (target : Nat)
  | call (target : Nat) (params : List Val)
  | capture (dst : Nat)
  | leave (x : Val)
  deriving Repr, DecidableEq, Inhabited

def frameSize (slots : Nat) : Word := UInt64.ofNat (((slots + 1) / 2) * 16)

def saveArgs (regs : Regs) (f : Frame) (i : Nat) : List Reg → Frame
  | [] => f
  | r::rs => saveArgs regs (f.write i (regs r)) (i+1) rs

/-- A source transition specifies only its visible ABI outputs. Clobbered
registers are not assumed preserved, nor does an unlisted output certify one. -/
structure Out where
  pc : Nat
  frame : Frame
  outputs : List (Reg × Word) := []

def Stmt.eval (s : Stmt) (fall : Nat) (f : Frame) (r : Regs) : Option Out :=
  match s with
  | .enter n k =>
    let sp := f.sp - 8
    let home : Frame := ⟨writeLE f.mem sp f.bp 8, sp, sp - frameSize k⟩
    some ⟨fall,saveArgs r home 0 (args.take n),[]⟩
  | .assign i x => some ⟨fall,f.write i (x.get f),[]⟩
  | .binary i op x y => (op.apply (x.get f) (y.get f)).map fun z => ⟨fall,f.write i z,[]⟩
  | .addr i a => some ⟨fall,f.write i (UInt64.ofNat a),[]⟩
  | .load i w a d => some ⟨fall,f.write i (readLE f.mem (a.get f + d) w.bytes),[]⟩
  | .store w a v d => some ⟨fall,f.store (a.get f + d) (v.get f) w,[]⟩
  | .jump q => some ⟨q,f,[]⟩
  | .branch c x y q => some ⟨if c.holds (x.get f) (y.get f) then q else fall,f,[]⟩
  | .call q vs => some ⟨q,f.push (UInt64.ofNat fall),args.zip (vs.map (Val.get f))⟩
  | .capture i => some ⟨fall,f.write i (r .ax),[]⟩
  | .leave x => some ⟨(readLE f.mem (f.bp+8) 8).toNat,
      ⟨f.mem,readLE f.mem f.bp 8,f.bp+8+8⟩,[(.ax,x.get f)]⟩

/-- Register-level instructions of the emitted subset. Relative offsets and
sign-extensions are resolved by the byte decoder, not by execution. -/
inductive Ins where
  | pushBP | movBP | alloc (bytes : Word)
  | get (r : Reg) (disp : Word) | put (r : Reg) (disp : Word)
  | mov (r : Reg) (value : Word) | lea (addr : Nat)
  | add | sub | mul | div | fromDX | clearDX | cmovB | band | bor | bxor | shl | shr
  | load (width : Width) (disp : Word) | store (width : Width) (disp : Word)
  | cmp | leave
  deriving Repr, DecidableEq, Inhabited

inductive Ctrl where
  | jmp (target : Nat) | jcc (cond : Test) (target : Nat) | call (target : Nat) | ret
  deriving Repr, DecidableEq, Inhabited

inductive Decoded where
  | plain (i : Ins) | transfer (c : Ctrl)
  deriving Repr, DecidableEq, Inhabited

structure CPU where
  f : Frame
  r : Regs
  cf : Bool
  zf : Bool

def CPU.set (t : CPU) (d : Reg) (x : Word) : CPU :=
  {t with r := fun reg => if reg = d then x else t.r reg}

def CPU.flags (t : CPU) (a b : Word) : CPU :=
  {t with cf := decide (a < b), zf := a == b}

def CPU.test (t : CPU) : Test → Bool
  | .lt => t.cf | .le => t.cf || t.zf | .eq => t.zf
  | .ge => !t.cf | .gt => !(t.cf || t.zf) | .ne => !t.zf

/-- Only flags consumed in this subset have observable semantics: CF/ZF
from CMP, CF from SUB and ZF from SHR. The last matters when a count
passed to REPE SCASQ could be zero. An effective shift by zero preserves it. -/
def Ins.exec (i : Ins) (t : CPU) : Option CPU :=
  let a := t.r .ax
  let b := t.r .cx
  match i with
  | .pushBP => some {t with f := t.f.push t.f.bp}
  | .movBP => some {t with f := {t.f with bp := t.f.sp}}
  | .alloc n => some {t with f := {t.f with sp := t.f.sp - n}}
  | .get d off => some (t.set d (readLE t.f.mem (t.f.bp + off) 8))
  | .put s off => some {t with f := t.f.store (t.f.bp + off) (t.r s)}
  | .mov d x => some (t.set d x)
  | .lea addr => some (t.set .ax (UInt64.ofNat addr))
  | .add => some (t.set .ax (a + b))
  | .sub => some ((t.set .ax (a - b)).flags a b)
  | .mul => some (t.set .ax (a * b))
  | .div =>
    if b == 0 || t.r .dx >= b then none else
      let n := (t.r .dx).toNat * 2^64 + a.toNat
      some ((t.set .ax (UInt64.ofNat (n / b.toNat))).set .dx (UInt64.ofNat (n % b.toNat)))
  | .fromDX => some (t.set .ax (t.r .dx))
  | .clearDX => some (t.set .dx 0)
  | .cmovB => some (if t.cf then t.set .ax (t.r .dx) else t)
  | .band => some (t.set .ax (a &&& b))
  | .bor => some (t.set .ax (a ||| b))
  | .bxor => some (t.set .ax (a ^^^ b))
  | .shl => some (t.set .ax (a <<< (b.toUInt8.toUInt64 &&& 63)))
  | .shr =>
    let count := b.toUInt8.toUInt64 &&& 63
    let x := a >>> count
    some { (t.set .ax x) with zf := if count == 0 then t.zf else x == 0 }
  | .load w d => some (t.set .ax (readLE t.f.mem (a+d) w.bytes))
  | .store w d => some {t with f := t.f.store (a+d) b w}
  | .cmp => some (t.flags a b)
  | .leave => some {t with f := ⟨t.f.mem,readLE t.f.mem t.f.bp 8,t.f.bp+8⟩}

def Ctrl.exec (i : Ctrl) (fall : Nat) (t : CPU) : Nat × CPU :=
  match i with
  | .jmp q => (q,t)
  | .jcc cond q => (if t.test cond then q else fall,t)
  | .call q => (q,{t with f := t.f.push (UInt64.ofNat fall)})
  | .ret => ((readLE t.f.mem t.f.sp 8).toNat, {t with f := {t.f with sp := t.f.sp+8}})

structure Block where
  body : List Ins
  tail : Option Ctrl := none
  deriving Repr, DecidableEq, Inhabited

def sweep (t : CPU) : List Ins → Option CPU
  | [] => some t
  | i::is => (i.exec t).bind fun u => sweep u is

def Block.run (b : Block) (fall : Nat) (t : CPU) : Option (Nat × CPU) :=
  (sweep t b.body).map fun u => match b.tail with
    | none => (fall,u)
    | some c => c.exec fall u

def Agrees (p : Nat × CPU) (out : Out) : Prop :=
  p.1 = out.pc ∧ p.2.f = out.frame ∧ ∀ r v, (r,v) ∈ out.outputs → p.2.r r = v

def Implements (b : Block) (s : Stmt) : Prop :=
  ∀ fall t, Option.Rel Agrees (b.run fall t) (s.eval fall t.f t.r)

end FormLang.Machine.Proc
