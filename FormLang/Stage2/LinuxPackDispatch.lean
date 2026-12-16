import FormLang.Stage2.LinuxPackMachine

/-! The common entry through the first arena bound check. The caller has
already performed the CALL with its command in RDX. The four arguments are
*not* supplied in the x86 working registers. They are recovered by loads
from RAM[9995..9998]. Payload pages need not be mapped for this prefix. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64
open LinuxPort (addr slot word)
open LinuxSeed (hostBase hostWords)

inductive Direction where
  | pack | unpack
  deriving DecidableEq, Repr

def Direction.id : Direction → Nat
  | .pack => 5
  | .unpack => 6

structure Request where
  dir : Direction
  dst : Nat
  src : Nat
  count : Nat
  width : Nat
  deriving Repr

/-- Only the four slot values are constrained, not unused RAM or scratch
registers. The arena and exclusive word bound are the launcher's values. -/
structure Entry (f : Nat) (q : Request) (x : XSt) : Prop where
  page : LinuxPort.Hit f false x.m
  df : x.df = false
  cmd : x.r 2 = q.dir.id
  limit : x.r 14 = hostWords
  base : x.r 15 = hostBase
  dst : word f x 9995 = q.dst
  src : word f x 9996 = q.src
  count : word f x 9997 = q.count
  width : word f x 9998 = q.width
  cells : q.dst < 2^64 ∧ q.src < 2^64 ∧ q.count < 2^64 ∧ q.width < 2^64

structure Dry (x y : XSt) : Prop extends Stable x y where
  mem : y.m.mem = x.m.mem

theorem Dry.refl (x) : Dry x x := ⟨.refl x,rfl⟩

theorem Dry.trans {x y z} (h : Dry x y) (g : Dry y z) : Dry x z :=
  ⟨h.toStable.trans g.toStable,g.mem.trans h.mem⟩

theorem Dry.flags (x a b) : Dry x (LinuxPack.flags x a b) :=
  ⟨⟨rfl, fun _ _ _ _ _ _ _ => rfl,fun u => u,fun u => u⟩,rfl⟩

theorem Dry.set (x : XSt) (d v : Nat)
    (writable : d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 6 ∨ d = 7 ∨ d = 8) : Dry x (x.set d v) := by
  refine ⟨⟨rfl,?_,fun h => h,fun h => h⟩,rfl⟩
  intro r h0 h1 h3 h6 h7 h8
  rw [set_r, ite_eq_right (show r ≠ d by omega)]

theorem Dry.word {x y} (h : Dry x y) (f i) : word f y i = word f x i :=
  congrFun h.mem (slot f i)

/-- The compare and branch are decoded separately. `landing` checks the
actual condition, next RIP and displacement, even on taken paths. -/
theorem cmpI (x : XSt) (pc bits r imm len : Nat) (cc : Cond) (rel : Int) (n v next : Nat)
    (f : code.lookup pc = some (.cmpI bits r imm,len))
    (g : code.lookup (pc+len) = some (.jcc cc rel,n))
    (reg : x.r r = v) (small : v < 2^bits)
    (landing : (if taken (flags x v imm) cc then target (pc+len+n) rel else pc+len+n) = next) :
    Steps pc x next (flags x v imm) := by
  refine .step (y := flags x v imm) f ?_ (.step g ?_ .refl)
  · rw [tick,reg,Nat.mod_eq_of_lt small]
  · rw [tick,landing]

private theorem command_page {x : XSt} {f i v} (h : LinuxPort.Hit f false x.m)
    (inside : 9980 ≤ i ∧ i ≤ 9999) (value : word f x i = v) (size : v < 2^64) :
    read x (addr i) 8 = some (v,touch x (addr i) (slot f i)) := by
  have tr := LinuxPort.translate h inside
  obtain ⟨_,e,_,_,_,eq⟩ := h
  have aligned : slot f i % 8 = 0 := by
    rw [← eq]; unfold slot addr X86.fr X86.nextBase; omega
  have atSlot : x.m.mem (slot f i) = v := value
  simp only [read,tr,aligned, Nat.zero_add, Nat.le_refl, ite_true, cell, Nat.sub_zero,
    atSlot, Isa.getB, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (show v < 256^8 from size)]
  rfl

def loaded (x : XSt) (f r i v : Nat) := (touch x (addr i) (slot f i)).set r v

@[simp] theorem flags_r (x a b r) : (flags x a b).r r = x.r r := rfl

@[simp] theorem loaded_r (x f d i v r) :
    (loaded x f d i v).r r = if r = d then v else x.r r := set_r ..

theorem load_slot {x : XSt} {f} (pc len r off i v : Nat)
    (op : code.lookup pc = some (.load r 3 off,len)) (page : LinuxPort.Hit f false x.m)
    (base : x.r 3 = addr 9980) (inside : 9980 ≤ i ∧ i ≤ 9999)
    (ea : addr 9980 + off = addr i) (value : word f x i = v) (size : v < 2^64) :
    Steps pc x (pc+len) (loaded x f r i v) := by
  apply one op
  rw [tick,base,ea,command_page page inside value size]; rfl

theorem load_arg {x : XSt} {f} (pc len r off i v : Nat)
    (op : code.lookup pc = some (.load r 3 off,len)) (page : LinuxPort.Hit f false x.m)
    (base : x.r 3 = addr 9980) (inside : 9980 ≤ i ∧ i ≤ 9999)
    (ea : addr 9980 + off = addr i) (value : word f x i = v) (size : v < 2^64)
    (dest : r = 6 ∨ r = 1 ∨ r = 7 ∨ r = 8) :
    ∃ y, Steps pc x (pc+len) y ∧ Dry x y ∧ ∀ k, y.r k = if k = r then v else x.r k := by
  refine ⟨_, load_slot pc len r off i v op page base inside ea value size,
    ⟨⟨rfl,?_,fun h => h,fun h => h⟩,rfl⟩, fun _ => loaded_r ..⟩
  intro k _ hc _ hs hd hw
  rw [loaded_r, ite_eq_right (show k ≠ r by omega)]

structure Args (q : Request) (x : XSt) : Prop where
  base : x.r 3 = addr 9980
  src : x.r 6 = q.src
  count : x.r 1 = q.count
  dst : x.r 7 = q.dst

private theorem dispatch_tests {x : XSt} {d : Direction} (cmd : x.r 2 = d.id) :
    Steps 0x180 x 0x1a6 (flags x d.id 6) := by
  let a := flags x d.id 7
  let b := flags x d.id 1
  let c := flags x d.id 4
  let e := flags x d.id 2
  have small : d.id < 2^32 := by cases d <;> decide
  have s := cmpI x 0x180 64 2 7 4 .aboveEq 358 6 d.id 0x18a rfl rfl cmd (by omega)
    (by cases d <;> rfl)
  have t := cmpI a 0x18a 32 2 1 3 .eq 278 6 d.id 0x193 rfl rfl cmd small (by cases d <;> rfl)
  have u := cmpI b 0x193 32 2 4 3 .eq 301 6 d.id 0x19c rfl rfl cmd small (by cases d <;> rfl)
  have v := cmpI c 0x19c 32 2 2 3 .below (-52) 2 d.id 0x1a1 rfl rfl cmd small (by cases d <;> rfl)
  have w := cmpI e 0x1a1 32 2 6 3 .above (-57) 2 d.id 0x1a6 rfl rfl cmd small (by cases d <;> rfl)
  exact s.trans (t.trans (u.trans (v.trans w)))

private theorem read_indices {f q x a} (h : Entry f q x) (da : Dry x a) (ptr : a.r 3 = addr 9980) :
    ∃ y, Steps 0x1ab a 0x1bd y ∧ Dry x y ∧ Args q y := by
  obtain ⟨b,t,db,rb⟩ := load_arg (x := a) 0x1ab 7 6 128 9996 q.src rfl (da.port h.page) ptr
    (by decide) rfl ((da.word ..).trans h.src) h.cells.2.1 (by decide)
  have xb := da.trans db
  obtain ⟨c,u,dc,rc⟩ := load_arg (x := b) 0x1b2 7 1 136 9997 q.count rfl (xb.port h.page)
    (by rw [rb]; exact ptr) (by decide) rfl ((xb.word ..).trans h.count) h.cells.2.2.1 (by decide)
  have xc := xb.trans dc
  obtain ⟨d,v,dd,rd⟩ := load_arg (x := c) 0x1b9 4 7 120 9995 q.dst rfl (xc.port h.page)
    (by rw [rc,rb]; exact ptr) (by decide) rfl ((xc.word ..).trans h.dst) h.cells.1 (by decide)
  refine ⟨_, t.trans (u.trans v), xc.trans dd, ?_⟩
  constructor <;> simp [rd,rc,rb,ptr]

theorem dispatch {f q x} (h : Entry f q x) :
    ∃ y, Steps 0x180 x 0x1c6 y ∧ Dry x y ∧ Args q y := by
  let a := (flags x q.dir.id 6).set 3 0x100137e0
  have s : Steps 0x1a6 (flags x q.dir.id 6) 0x1ab a :=
    one (op := .mov 3 0x100137e0) (len := 5) rfl rfl
  have da : Dry x a := (Dry.flags ..).trans (.set _ _ _ (by decide))
  obtain ⟨d,t,xd,regs⟩ := read_indices h da (by simp [a,addr])
  have cmd := (xd.regs 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans h.cmd
  have w := cmpI d 0x1bd 32 2 3 3 .belowEq 140 6 q.dir.id 0x1c6 rfl rfl cmd
    (by cases q.dir <;> decide) (by cases q.dir <;> rfl)
  exact ⟨_, (dispatch_tests h.cmd).trans (s.trans (t.trans w)), xd.trans (.flags ..),
    ⟨regs.base,regs.src,regs.count,regs.dst⟩⟩

end FormLang.Stage2.LinuxPack
