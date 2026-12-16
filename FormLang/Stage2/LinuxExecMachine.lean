import FormLang.Stage2.LinuxExecBytes
import FormLang.Hardware.X86Leaf

/-! Sequential Intel 64 projection for the admitted instruction forms (Intel
SDM 253665-086US, Vol. 2). All 16 GPRs are UInt64. Only CF and ZF are read.
Memory uses Hardware.MemoryAccess, including per-byte translation and faults.
The RX image is separate, immutable and at imageBase. Control offsets denote
nonwrapping in-image RIPs on the proved paths. Ordinary near RET assumes
no CET and a valid caller. SYSCALL is a boundary, not a modeled kernel.
Single thread, no asynchronous events, speculation, MMIO or timing. MFENCE
has no data effect in this sequential projection. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open Hardware MemoryAccess
open SysVLeaf (Gpr)

structure State where
  reg : Gpr → UInt64
  mem : Ram
  cf : Bool
  zf : Bool
  df : Bool

def signed8 (d : UInt8) : Int := if d.toNat < 128 then d.toNat else (d.toNat : Int) - 256

def signed32 (d : UInt32) := Backend.X64.s32 d.toNat

namespace State

def set (x : State) (r : Gpr) (v : UInt64) : State :=
  { x with reg := fun q => if q = r then v else x.reg q }

def setFlags (x : State) (cf zf : Bool) : State := { x with cf, zf }

def add (x : State) : State :=
  let (v, f) := IntegerControl.add64 (x.reg .rax) (x.reg .rdx)
  (x.set .rax v).setFlags f.cf f.zf

def sub (x : State) : State :=
  let a := x.reg .rax
  let b := x.reg .rdx
  (x.set .rax (a-b)).setFlags (a.toNat < b.toNat) (a-b == 0)

/-- SBB RDX,RDX. The borrow test is on the widened unsigned sum, including
when RDX is already all ones. The subtraction itself wraps. -/
def sbb (x : State) : State :=
  let a := x.reg .rdx
  let b : UInt64 := if x.cf then 1 else 0
  let v := a-a-b
  (x.set .rdx v).setFlags (a.toNat < a.toNat + b.toNat) (v == 0)

def invert (x : State) := x.set .rdx (~~~x.reg .rdx)

def mask (x : State) :=
  let v := x.reg .rax &&& x.reg .rdx
  (x.set .rax v).setFlags false (v == 0)

def cmp (x : State) :=
  x.setFlags ((x.reg .rax).toNat < (x.reg .r14).toNat) (x.reg .rax == x.reg .r14)

/-- CMP EAX,imm32 reads only the low 32 bits and does not write RAX. -/
def cmpEax (x : State) (v : UInt32) :=
  let a := (x.reg .rax).toNat % 2^32
  x.setFlags (a < v.toNat) (a == v.toNat)

def test (x : State) := x.setFlags false ((x.reg .rax &&& x.reg .rax) == 0)

def bp (x : State) (d : UInt8) := (((x.reg .rbp).toNat + signed8 d) % (2^64 : Int)).toNat

def sib (x : State) := ((x.reg .r15).toNat + 8*(x.reg .rax).toNat) % 2^64

def sys (x : State) (ip : Nat) : SysVLeaf.State :=
  ⟨x.reg, UInt64.ofNat (LinuxSeed.imageBase + ip), x.df⟩

theorem add_value (x : State) : (x.add.reg .rax).toNat =
    ((x.reg .rax).toNat + (x.reg .rdx).toNat) % 2^64 := UInt64.toNat_add ..

/-- No postulated saturating machine operation. SUB and SBB both wrap,
NOT builds a mask from the borrow, and AND produces the truncated result. -/
theorem sub_value (x : State) : (x.sub.sbb.invert.mask.reg .rax).toNat =
    (x.reg .rax).toNat - (x.reg .rdx).toNat := by
  let a := x.reg .rax
  let b := x.reg .rdx
  change ((a-b) &&& ~~~(b-b-(if decide (a.toNat < b.toNat) then 1 else 0))).toNat =
    a.toNat - b.toNat
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true, ite_true, UInt64.sub_self, show ~~~(0-1 : UInt64) = 0 from rfl,
      UInt64.and_zero, Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
    rfl
  · have le : b ≤ a := Nat.le_of_not_lt h
    simp [h, UInt64.toNat_sub_of_le _ _ le]

end State

def jump (fall : Nat) (d : Int) (x : State) : Option (Nat × State) :=
  let dst := (fall : Int) + d
  if 0 ≤ dst then some (dst.toNat, x) else none

theorem jump_eq {fall target : Nat} {d : Int} (h : (fall : Int) + d = target) (x : State) :
    jump fall d x = some (target,x) := by simp [jump, h]

private def read (e : Env) (x : State) (fall : Nat) (r : Gpr) (a : Nat) :=
  (load e x.mem a 8).toOption.map fun v => (fall, x.set r (UInt64.ofNat v))

private def write (e : Env) (x : State) (fall a : Nat) (v : UInt64) :=
  (store e x.mem a 8 v.toNat).toOption.map fun m => (fall, { x with mem := m })

/-- A single primitive instruction, independently of which slot emitted it.
A failing data access, a target below the image, or a syscall has no normal
transition. The successful simulations below never rely on a fault. -/
def tick (e : Env) (ip : Nat) (x : State) (op : Op) : Option (Nat × State) :=
  let fall := ip + op.len
  let flags : IntegerControl.Flags := ⟨x.cf, x.zf, false, false⟩
  match op with
  | .nop | .mfence => some (fall,x)
  | .movabs n => some (fall,x.set .rax n)
  | .loadA d => read e x fall .rax (x.bp d)
  | .loadD d => read e x fall .rdx (x.bp d)
  | .saveA d => write e x fall (x.bp d) (x.reg .rax)
  | .addAD => some (fall,x.add)
  | .subAD => some (fall,x.sub)
  | .sbbDD => some (fall,x.sbb)
  | .notD => some (fall,x.invert)
  | .andAD => some (fall,x.mask)
  | .cmpALimit => some (fall,x.cmp)
  | .cmpEax v => some (fall,x.cmpEax v)
  | .testA => some (fall,x.test)
  | .loadAt => read e x fall .rax x.sib
  | .storeAt => write e x fall x.sib (x.reg .rdx)
  | .jb d => if IntegerControl.taken flags .below then jump fall (signed8 d) x else some (fall,x)
  | .jne d => if IntegerControl.taken flags .zero then some (fall,x) else jump fall (signed8 d) x
  | .jz d => if IntegerControl.taken flags .zero then jump fall (signed32 d) x else some (fall,x)
  | .jmp8 d => jump fall (signed8 d) x
  | .jmp d => jump fall (signed32 d) x
  | .movEdi n => some (fall,x.set .rdi (UInt64.ofNat n.toNat))
  | .movEax n => some (fall,x.set .rax (UInt64.ofNat n.toNat))
  | .ret => do
    let u ← (X86Leaf.returnValue e x.mem (x.sys ip) (x.reg .rax)).toOption
    if LinuxSeed.imageBase ≤ u.rip.toNat then
      some (u.rip.toNat - LinuxSeed.imageBase, { x with reg := u.reg, df := u.df })
    else none
  | .syscall => none

/-- Count individual x86 instructions, not bytes, slots, or clock cycles. -/
inductive Steps (bs : Bytes) (e : Env) : Nat → State → Nat → State → Nat → Prop where
  | refl {ip x} : Steps bs e ip x ip x 0
  | step {ip x op j y stop z n} : fetch bs ip = some op → tick e ip x op = some (j,y) →
      Steps bs e j y stop z n → Steps bs e ip x stop z (n+1)

variable {bs : Bytes} {e : Env} {ip j k n m : Nat} {x y z : State} {op : Op} {rest : List Op}

theorem Steps.trans (h : Steps bs e ip x j y n) (next : Steps bs e j y k z m) :
    Steps bs e ip x k z (n+m) := by
  induction h with
  | refl => simpa using next
  | step f t _ ih => rw [Nat.add_right_comm]; exact .step f t (ih next)

theorem Steps.unique (h : Steps bs e ip x j y n) (other : Steps bs e ip x k z n) :
    j = k ∧ y = z := by
  induction h generalizing k z with
  | refl => cases other; exact ⟨rfl,rfl⟩
  | step f t _ ih =>
    cases other with
    | step f' t' rest =>
      cases Option.some.inj (f.symm.trans f')
      cases Option.some.inj (t.symm.trans t')
      exact ih rest

theorem Block.one (h : Block bs ip (op :: rest)) (t : tick e ip x op = some (j,y)) :
    Steps bs e ip x j y 1 := .step h.head t .refl

theorem Block.nops (h : Block bs ip (List.replicate n .nop ++ rest)) (e : Env) (x : State) :
    Steps bs e ip x (ip+n) x n ∧ Block bs (ip+n) rest := by
  induction n generalizing ip with
  | zero => exact ⟨.refl,h⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append] at h
    obtain ⟨run, after⟩ := ih (ip := ip+1) h.tail
    rw [show ip + (n + 1) = ip + 1 + n by omega]
    exact ⟨.step h.head rfl run, after⟩

theorem tick_loadA {d v} (a : load e x.mem (x.bp d) 8 = .ok v) :
    tick e ip x (.loadA d) = some (ip+4,x.set .rax (UInt64.ofNat v)) := by
  simp only [tick, read, a]; rfl

theorem tick_loadD {d v} (a : load e x.mem (x.bp d) 8 = .ok v) :
    tick e ip x (.loadD d) = some (ip+4,x.set .rdx (UInt64.ofNat v)) := by
  simp only [tick, read, a]; rfl

theorem tick_saveA {d mem} (a : store e x.mem (x.bp d) 8 (x.reg .rax).toNat = .ok mem) :
    tick e ip x (.saveA d) = some (ip+4,{x with mem}) := by
  simp only [tick, write, a]; rfl

theorem tick_loadAt {v} (a : load e x.mem x.sib 8 = .ok v) :
    tick e ip x .loadAt = some (ip+4,x.set .rax (UInt64.ofNat v)) := by
  simp only [tick, read, a]; rfl

theorem tick_storeAt {mem} (a : store e x.mem x.sib 8 (x.reg .rdx).toNat = .ok mem) :
    tick e ip x .storeAt = some (ip+4,{x with mem}) := by
  simp only [tick, write, a]; rfl

end FormLang.Stage2.LinuxExec
