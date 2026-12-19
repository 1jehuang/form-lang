import FormLang.Machine.Proc
import FormLang.Machine.BootTables

namespace FormLang.Machine.BootLong
open BootTables

/- Concrete long-mode pattern semantics, not a hardware progress theorem.
Requires the linked image loaded coherently, zero BSS, valid kernel mappings,
GDT and privilege, enabled FPU/SSE, supported MSRs, uninterrupted execution
and successful privileged operations. OUT specifies requests, not acceptance
or timing by the legacy PICs/PIT. RAM at handoff includes prior table writes
and hardware side effects (e.g. the busy bit), not pristine loader RAM. -/
abbrev Writes := List (Nat × Nat)

def outs (f : Image) (pc : Nat) : Nat → Option Writes
  | 0 => some []
  | n+1 => do
    guard (f[index pc]? == some 0xb0 && f[index (pc+2)]? == some 0xe6)
    let al ← readLE f (pc+1) 1
    let port ← readLE f (pc+3) 1
    return (port,al) :: (← outs f (pc+4) n)

def ports : Writes := [(32,17),(160,17),(33,32),(161,40),(33,4),(161,2),
  (33,1),(161,1),(33,254),(161,255),(67,52),(64,156),(64,46)]

/-- XOR EAX; MOV EDX; WRMSR; INC ECX; MOV EAX; XOR EDX; WRMSR;
MOV ECX; MOV EAX; WRMSR. First MOV ECX also covered by BootTables.fixed. -/
def msrs (f : Image) : Option Writes := do
  guard (matchesAt f 0x1001aa #[0xb9] && matchesAt f 0x1001af #[0x31,0xc0,0xba] &&
    matchesAt f 0x1001b6 #[0x0f,0x30,0xff,0xc1,0xb8] &&
    matchesAt f 0x1001bf #[0x31,0xd2,0x0f,0x30,0xb9] &&
    matchesAt f 0x1001c8 #[0xb8] && matchesAt f 0x1001cd #[0x0f,0x30])
  let cx ← readLE f 0x1001ab 4
  let dx ← readLE f 0x1001b2 4
  let sys ← readLE f 0x1001bb 4
  let mask ← readLE f 0x1001c4 4
  let ax ← readLE f 0x1001c9 4
  return [(cx,dx * 2^32),((cx+1)%2^32,sys),(mask,ax)]

def target (f : Image) (pc : Nat) : Option Int := do
  guard (f[index pc]? == some 0xe8)
  return (↑(pc+5) : Int) + signed 4 (← readLE f (pc+1) 4)

def accept (f : Array UInt8) (startPC trapPC : Nat) : Bool :=
  BootTables.accept f &&
  decide (msrs f = some [(0xc0000081,0x13000800000000),(0xc0000082,0x100430),
    (0xc0000084,0xffffffff)]) &&
  decide (outs f 0x1001cf 13 = some ports) &&
  matchesAt f 0x100203 #[0x48,0x89,0xdf] &&
  matchesAt f 0x1004b5 #[0x48,0x89,0xe7] &&
  decide (target f 0x100206 = some (↑startPC)) &&
  decide (target f 0x1004b8 = some (↑trapPC))

theorem setup {f : Image} {s t : Nat} (h : accept f s t = true) :
    fixed f = true ∧ descriptor f = some (0x123000,0x16d000,104,0x122028,103) ∧
    tables f = some (0x123070,0x100220,33,527,0x100187) ∧
    msrs f = some [(0xc0000081,0x13000800000000),(0xc0000082,0x100430),
      (0xc0000084,0xffffffff)] ∧ outs f 0x1001cf 13 = some ports := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,_⟩,_⟩,_⟩,_⟩ := h
  obtain ⟨x,y,z⟩ := layout a
  exact ⟨x,y,z,b,c⟩

/-- MOV into RDI followed by near CALL. -/
def invoke (f : Image) (pc : Nat) (arg : UInt64) (c : Proc.CPU) :
    Option (Int × Proc.CPU) := do
  let dst ← target f pc
  return (dst,{ (c.set .di arg) with f := c.f.push (UInt64.ofNat (pc+5)) })

/-- Register projection of the fixed prefix and decoded setup trace.
The last XOR EDX clears CF and sets ZF. Subsequent MOV AL preserves EAX[31:8]. -/
def run (valid : Bool) (desc : Option (Nat × Nat × Nat × Nat × Nat)) (ms io : Option Writes) (dst : Option Int) (rbx : UInt64) (c : Proc.CPU) : Option (Int × Proc.CPU) := do
  guard valid
  let (_,sp,_,_,_) ← desc
  let some [_,_,(cx,ax)] := ms | none
  let some (_,al) := (← io).getLast? | none
  let regs := ((c.set .cx (UInt64.ofNat cx)).set .dx 0).set .ax (UInt64.ofNat (ax/256*256+al))
  let pc ← dst
  return (pc,{ (regs.set .di rbx.toUInt32.toUInt64) with f := ({ c.f with sp := UInt64.ofNat sp } : Proc.Frame).push 0x10020b, cf := false, zf := true })

def start (f : Image) := run (fixed f && matchesAt f 0x100203 #[0x48,0x89,0xdf]) (descriptor f) (msrs f) (outs f 0x1001cf 13) (target f 0x100206)

def trap (f : Image) (c : Proc.CPU) : Option (Int × Proc.CPU) := do
  guard (matchesAt f 0x1004b5 #[0x48,0x89,0xe7])
  invoke f 0x1004b8 c.f.sp c


theorem handoff {f : Image} {s t : Nat} (h : accept f s t = true)
    (rbx : UInt64) (c : Proc.CPU) :
    (∃ post : Proc.CPU, start f rbx c = some (↑s,post) ∧
      post.r .di = rbx.toUInt32.toUInt64 ∧ (post.r .di).toNat = rbx.toNat % 2^32 ∧
      post.r .ax = 0xffffff2e ∧ post.r .cx = 0xc0000084 ∧ post.r .dx = 0 ∧
      post.f.sp = 0x16cff8 ∧ post.f.bp = c.f.bp ∧
      post.f.mem = Proc.writeLE c.f.mem 0x16cff8 0x10020b 8) ∧
    trap f c = some (↑t,{ (c.set .di c.f.sp) with f := c.f.push 0x1004bd }) := by
  obtain ⟨fx,d,_,m,o⟩ := setup h
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,a⟩,b⟩,u⟩,v⟩ := h
  unfold start trap invoke
  simp only [fx,a,b,d,m,o,u,v]
  simp only [run, Bool.true_and, guard, pure, bind, Option.bind, ite_true, show ports.getLast? = some (64,46) by rfl]
  simp only [Proc.Frame.push, Proc.Frame.store, Proc.Width.bytes, show UInt64.ofNat 1495040 - 8 = 1495032 by decide, show UInt64.ofNat (1049784 + 5) = 1049789 by decide]
  constructor
  · refine ⟨_,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    change rbx.toUInt32.toUInt64.toNat = _
    simp
  · trivial

end FormLang.Machine.BootLong
