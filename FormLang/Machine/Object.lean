import FormLang.Isa
import FormLang.Machine.ProcRAM

/-! The hosted object back end, including dynamic register assignment and
stack fallback. Unlike the mathematical, unbounded ISA, the production ABI
uses modular 64-bit words and byte-addressed RAM. Wide addresses are cell
indices, narrow addresses are byte offsets. One coherent RAM contains *both*
guest and private data: frame separation is an explicit access condition. -/
namespace FormLang.Machine.Obj
open Isa Proc

abbrev Bank := Nat → Word

def put (r : Bank) (i : Nat) (v : Word) : Bank := fun j => if j = i then v else r j

structure State where
  r : Bank
  mem : RAM

def State.set (s : State) (i : Nat) (v : Word) := {s with r := put s.r i v}

def State.addr (s : State) (gp : Word) (i : Nat) (wide : Bool) :=
  if wide then gp + s.r i * 8 else gp + s.r i

def basic (gp : Word) (s : State) : Basic → State
  | .li d n => s.set d (UInt64.ofNat n)
  | .add d a b => s.set d (s.r a + s.r b)
  | .sub d a b => s.set d (if s.r a < s.r b then 0 else s.r a - s.r b)
  | .ld d a => s.set d (readLE s.mem (s.addr gp a true) 8)
  | .ldw w d a => s.set d (readLE s.mem (s.addr gp a false) w.bytes)
  | .st a b => {s with mem := writeLE s.mem (s.addr gp a true) (s.r b) 8}
  | .stw w a b => {s with mem := writeLE s.mem (s.addr gp a false) (s.r b) w.bytes}
  | .fence => s

def effect (gp : Word) (s : State) : Instr → State
  | .basic b => basic gp s b
  | _ => s

def next (s : State) (p : Int) : Instr → Int
  | .basic _ => p + 1
  | .jmp d => p + d
  | .bz i d => if s.r i = 0 then p + d else p + 1

/-- Register numbers are ModRM numbers. Only CF and ZF are observed in this
instruction subset. The code has no non-fence observable MMIO operations. -/
structure HW where
  r : Bank
  mem : RAM
  cf : Bool
  zf : Bool

def HW.set (t : HW) (i : Nat) (v : Word) := {t with r := put t.r i v}

def HW.push (t : HW) (v : Word) : HW :=
  {t.set 4 (t.r 4 - 8) with mem := writeLE t.mem (t.r 4 - 8) v 8}

def HW.pop (t : HW) (i : Nat) := (t.set 4 (t.r 4 + 8)).set i (readLE t.mem (t.r 4) 8)

def HW.ret (t : HW) := (readLE t.mem (t.r 4) 8, t.set 4 (t.r 4 + 8))

def HW.minus (t : HW) (i : Nat) (v : Word) :=
  {t.set i (t.r i - v) with cf := decide (t.r i < v), zf := t.r i == v}

inductive Uop where
  | imm (d : Nat) (v : Word)
  | mov (d x : Nat)
  | lea (d x y : Nat) (scale : Word)
  | offset (d x : Nat) (disp : Word)
  | load (n d x : Nat) (disp : Word)
  | store (n x : Nat) (disp : Word) (v : Nat)
  | zero (d : Nat)
  | sub (d x : Nat)
  | addMem (d x : Nat) (disp : Word)
  | subMem (d x : Nat) (disp : Word)
  | cmovB (d x : Nat)
  | test (x : Nat)
  | cmpZero (x : Nat) (disp : Word)
  | push (x : Nat)
  | pop (d : Nat)
  | mfence
  deriving Inhabited, Repr, DecidableEq

def exec (t : HW) : Uop → HW
  | .imm d v => t.set d v
  | .mov d x => t.set d (t.r x)
  | .lea d x y k => t.set d (t.r x + t.r y * k)
  | .offset d x a => t.set d (t.r x + a)
  | .load n d x a => t.set d (readLE t.mem (t.r x + a) n)
  | .store n x a v => {t with mem := writeLE t.mem (t.r x + a) (t.r v) n}
  | .zero d => {t.set d 0 with cf := false, zf := true}
  | .sub d x => t.minus d (t.r x)
  | .addMem d x a =>
    let y := t.r d + readLE t.mem (t.r x + a) 8
    {t.set d y with cf := decide (y < t.r d), zf := y == 0}
  | .subMem d x a => t.minus d (readLE t.mem (t.r x + a) 8)
  | .cmovB d x => if t.cf then t.set d (t.r x) else t
  | .test x => {t with cf := false, zf := t.r x == 0}
  | .cmpZero x a => {t with cf := false, zf := readLE t.mem (t.r x + a) 8 == 0}
  | .push x => t.push (t.r x)
  | .pop d => t.pop d
  | .mfence => t

def linear (t : HW) (xs : List Uop) := xs.foldl exec t

inductive Node where
  | op (i : Uop)
  | jump (d : Int)
  | jz (d : Int)
  | ret
  deriving Repr, DecidableEq, Inhabited

abbrev Homes := Nat → Nat

def used (h : Homes) (i : Nat) : Bool := i < 27 && h i ≤ 12 && h i != 4

def arg : Nat → Nat
  | 0 => 7 | 1 => 6 | 2 => 2 | 3 => 1 | 4 => 8 | _ => 9

structure Valid (h : Homes) : Prop where
  inj : ∀ i j, used h i → used h j → h i = h j → i = j
  abi : ∀ i, used h i → i < 6 → h i = arg i

inductive Mode where
  | regs (h : Homes)
  | spill

def Mode.has : Mode → Nat → Bool
  | .regs h => used h
  | .spill => fun i => i < 27

def Mode.Good : Mode → Prop
  | .regs h => Valid h
  | .spill => True

def Mode.words : Mode → Nat
  | .regs _ => 6
  | .spill => 27

def operands : Basic → List Nat
  | .li d _ => [d]
  | .add d a b | .sub d a b => [d,a,b]
  | .ld d a | .ldw _ d a => [d,a]
  | .st a v | .stw _ a v => [a,v]
  | .fence => []

def usedBy (m : Mode) : Instr → Bool
  | .basic b => (operands b).all m.has
  | .bz i _ => m.has i
  | .jmp _ => true

def regOps (h : Homes) : Basic → List Uop
  | .li d n => [.imm (h d) (UInt64.ofNat n)]
  | .add d a b => [.lea (h d) (h a) (h b) 1]
  | .sub d a b => [.mov 14 (h a),.zero 13,.sub 14 (h b),.cmovB 14 13,.mov (h d) 14]
  | .ld d a => [.lea 14 15 (h a) 8,.load 8 (h d) 14 0]
  | .ldw k d a => [.lea 14 15 (h a) 1,.load k.bytes (h d) 14 0]
  | .st a v => [.lea 14 15 (h a) 8,.store 8 14 0 (h v)]
  | .stw k a v => [.lea 14 15 (h a) 1,.store k.bytes 14 0 (h v)]
  | .fence => [.mfence]

def disp (i : Nat) : Word := UInt64.ofNat (8*i) - 104

def getSlot (d i : Nat) := Uop.load 8 d 11 (disp i)
def setSlot (i : Nat) := Uop.store 8 11 (disp i) 0

def spillOps : Basic → List Uop
  | .li d n => [.imm 0 (UInt64.ofNat n),setSlot d]
  | .add d a b => [getSlot 0 a,.addMem 0 11 (disp b),setSlot d]
  | .sub d a b => [getSlot 0 a,.zero 1,.subMem 0 11 (disp b),.cmovB 0 1,setSlot d]
  | .ld d a => [getSlot 0 a,.lea 0 10 0 8,.load 8 0 0 0,setSlot d]
  | .ldw k d a => [getSlot 0 a,.lea 0 10 0 1,.load k.bytes 0 0 0,setSlot d]
  | .st a v => [getSlot 0 a,.lea 0 10 0 8,getSlot 1 v,.store 8 0 0 1]
  | .stw k a v => [getSlot 0 a,.lea 0 10 0 1,getSlot 1 v,.store k.bytes 0 0 1]
  | .fence => [.mfence]

def ops : Mode → Instr → List Uop
  | .regs h, .basic b => regOps h b
  | .spill, .basic b => spillOps b
  | .regs h, .bz i _ => [.test (h i)]
  | .spill, .bz i _ => [.cmpZero 11 (disp i)]
  | _, .jmp _ => []

/-- A successful branch guard records precisely the ZF needed by JZ. -/
def Flag (s : State) (t : HW) : Instr → Prop
  | .bz i _ => t.zf = (s.r i == 0)
  | _ => True

end FormLang.Machine.Obj
