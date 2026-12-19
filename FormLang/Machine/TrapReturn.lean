import Std

namespace FormLang.Machine.TrapReturn

/- Fixed image signature, one row per instruction. Assume executable mapping
of this file slice at bootDispatch, stable code and the indicated x86-64
instruction interpretations. This is not a verified decoder or loader. -/
def signature : List UInt8 := [
  0x4c, 0x8b, 0x64, 0x24, 0x78, --   10048d: mov    0x78(%rsp),%r12
  0x48, 0x83, 0x7c, 0x24, 0x70, 0x0f, --   100492: cmpq   $0xf,0x70(%rsp)
  0x75, 0x03, --   100498: jne    10049d <bootSnapshot>
  0x45, 0x31, 0xe4, --   10049a: xor    %r12d,%r12d
  0x4c, 0x8b, 0xac, 0x24, 0x88, 0x00, 0x00, 0x00, --   10049d: mov    0x88(%rsp),%r13
  0x4c, 0x8b, 0xb4, 0x24, 0xa0, 0x00, 0x00, 0x00, --   1004a5: mov    0xa0(%rsp),%r14
  0x4c, 0x8b, 0xbc, 0x24, 0x98, 0x00, 0x00, 0x00, --   1004ad: mov    0x98(%rsp),%r15
  0x48, 0x89, 0xe7, --   1004b5: mov    %rsp,%rdi
  0xe8, 0x21, 0x0e, 0x00, 0x00, --   1004b8: call   1012de <fk_1_kernelTrap>
  0x48, 0x83, 0xbc, 0x24, 0x90, 0x00, 0x00, 0x00, 0x23, --   1004bd: cmpq   $0x23,0x90(%rsp)
  0x0f, 0x85, 0x3f, 0xfd, 0xff, 0xff, --   1004c6: jne    10020b <bootFatal>
  0x48, 0x89, 0xe7, --   1004cc: mov    %rsp,%rdi
  0xeb, 0x03, --   1004cf: jmp    1004d4 <bootValidate>
  0x45, 0x31, 0xe4, --   1004d1: xor    %r12d,%r12d
  0x48, 0x89, 0xfc, --   1004d4: mov    %rdi,%rsp
  0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, --   1004d7: mov    0x88(%rsp),%rax
  0x48, 0x0b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, --   1004df: or     0xa0(%rsp),%rax
  0x48, 0xc1, 0xe8, 0x2f, --   1004e7: shr    $0x2f,%rax
  0x0f, 0x85, 0x1a, 0xfd, 0xff, 0xff, --   1004eb: jne    10020b <bootFatal>
  0x48, 0xc7, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x23, 0x00, 0x00, 0x00, --   1004f1: movq   $0x23,0x90(%rsp)
  0x48, 0xc7, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x1b, 0x00, 0x00, 0x00, --   1004fd: movq   $0x1b,0xa8(%rsp)
  0x48, 0x8b, 0x94, 0x24, 0x98, 0x00, 0x00, 0x00, --   100509: mov    0x98(%rsp),%rdx
  0x48, 0x81, 0xa4, 0x24, 0x98, 0x00, 0x00, 0x00, 0xd5, 0x0d, 0x25, 0x00, --   100511: andq   $0x250dd5,0x98(%rsp)
  0x48, 0x81, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x02, 0x02, 0x00, 0x00, --   10051d: orq    $0x202,0x98(%rsp)
  0x49, 0x81, 0xfc, 0x00, 0x01, 0x00, 0x00, --   100529: cmp    $0x100,%r12
  0x75, 0x48, --   100530: jne    10057a <bootIret>
  0x48, 0x81, 0x7c, 0x24, 0x78, 0x00, 0x01, 0x00, 0x00, --   100532: cmpq   $0x100,0x78(%rsp)
  0x75, 0x3d, --   10053b: jne    10057a <bootIret>
  0x4c, 0x3b, 0xac, 0x24, 0x88, 0x00, 0x00, 0x00, --   10053d: cmp    0x88(%rsp),%r13
  0x75, 0x33, --   100545: jne    10057a <bootIret>
  0x4c, 0x3b, 0x6c, 0x24, 0x60, --   100547: cmp    0x60(%rsp),%r13
  0x75, 0x2c, --   10054c: jne    10057a <bootIret>
  0x4c, 0x3b, 0xb4, 0x24, 0xa0, 0x00, 0x00, 0x00, --   10054e: cmp    0xa0(%rsp),%r14
  0x75, 0x22, --   100556: jne    10057a <bootIret>
  0x49, 0x39, 0xd7, --   100558: cmp    %rdx,%r15
  0x75, 0x1d, --   10055b: jne    10057a <bootIret>
  0x4c, 0x3b, 0xbc, 0x24, 0x98, 0x00, 0x00, 0x00, --   10055d: cmp    0x98(%rsp),%r15
  0x75, 0x13, --   100565: jne    10057a <bootIret>
  0x4c, 0x3b, 0x7c, 0x24, 0x20, --   100567: cmp    0x20(%rsp),%r15
  0x75, 0x0c, --   10056c: jne    10057a <bootIret>
  0x49, 0xf7, 0xc7, 0x28, 0xf5, 0xff, 0xff, --   10056e: test   $0xfffffffffffff528,%r15
  0x75, 0x03, --   100575: jne    10057a <bootIret>
  0xf9, --   100577: stc
  0xeb, 0x01, --   100578: jmp    10057b <bootPop>
  0xf8, --   10057a: clc
  0x41, 0x5f, --   10057b: pop    %r15
  0x41, 0x5e, --   10057d: pop    %r14
  0x41, 0x5d, --   10057f: pop    %r13
  0x41, 0x5c, --   100581: pop    %r12
  0x41, 0x5b, --   100583: pop    %r11
  0x41, 0x5a, --   100585: pop    %r10
  0x41, 0x59, --   100587: pop    %r9
  0x41, 0x58, --   100589: pop    %r8
  0x5d, --   10058b: pop    %rbp
  0x5f, --   10058c: pop    %rdi
  0x5e, --   10058d: pop    %rsi
  0x5a, --   10058e: pop    %rdx
  0x59, --   10058f: pop    %rcx
  0x5b, --   100590: pop    %rbx
  0x58, --   100591: pop    %rax
  0x73, 0x08, --   100592: jae    10059c <bootSlowReturn>
  0x48, 0x8b, 0x64, 0x24, 0x28, --   100594: mov    0x28(%rsp),%rsp
  0x48, 0x0f, 0x07, --   100599: sysretq
  0x48, 0x83, 0xc4, 0x10, --   10059c: add    $0x10,%rsp
  0x48, 0xcf --   1005a0: iretq
]

def accept (f : Array UInt8) : Bool :=
  (List.range signature.length).all fun i =>
    f[4096 + (0x10048d - 0x100000) + i]? == signature[i]?

theorem fetched {f : Array UInt8} (h : accept f = true) (i : Nat)
    (hi : i < signature.length) :
    f[4096 + (0x10048d - 0x100000) + i]? = some signature[i] := by
  unfold accept at h
  simpa [hi] using (List.all_eq_true.mp h i (List.mem_range.mpr hi))

abbrev W := BitVec 64
/-- Little-endian qword reads at byte offsets from trusted kernel RSP.
Assume stable, writable, nonwrapping 176-byte frame, single CPU, IF clear,
no asynchronous faults/NMI during stack switches. kernelTrap returns with
RSP and R12..R15 preserved, otherwise arbitrary new frame. -/
abbrev Frame := Nat → W

structure Saved where
  tag : W
  ip : W
  sp : W
  flags : W

def snapshot (e : Frame) : Saved :=
  ⟨if e 112 = 15 then 0 else e 120, e 136, e 160, e 152⟩

def clean (x : W) := (x &&& 0x250dd5) ||| 0x202

def force (f : Frame) : Frame := fun i =>
  if i = 144 then 35 else if i = 168 then 27 else if i = 152 then clean (f i) else f i

def carry (s : Saved) (f : Frame) : Bool :=
  s.tag == 256 && f 120 == 256 && s.ip == f 136 && s.ip == f 96 &&
  s.sp == f 160 && s.flags == f 152 && s.flags == force f 152 &&
  s.flags == f 32 && (s.flags &&& 0xfffffffffffff528) == 0

inductive Reg where
  | r15 | r14 | r13 | r12 | r11 | r10 | r9 | r8 | rbp | rdi | rsi | rdx | rcx | rbx | rax
  deriving DecidableEq
open Reg

structure Stack where
  off : Nat
  cf : Bool
  regs : Reg → W

def pop (m : Frame) (p : Stack) (r : Reg) : Stack :=
  ⟨p.off + 8, p.cf, fun q => if q = r then m p.off else p.regs q⟩

def restore (m : Frame) (c : Bool) :=
  [r15,r14,r13,r12,r11,r10,r9,r8,rbp,rdi,rsi,rdx,rcx,rbx,rax].foldl
    (pop m) ⟨0,c,fun _ => 0⟩

theorem popped (f : Frame) (c : Bool) :
    let p := restore (force f) c
    p.off = 120 ∧ p.cf = c ∧ (∀ r, p.regs r = f (8 * r.ctorIdx)) ∧
    p.off + 16 = 136 ∧ p.off + 40 = 160 := by
  simp only [restore, List.foldl_cons, List.foldl_nil, pop]
  refine ⟨by trivial,by trivial,?_,by trivial,by trivial⟩
  intro r
  cases r <;> rfl

structure User where
  regs : Reg → W
  ip : W
  cs : W
  flags : W
  sp : W
  ss : W

/- Assume long mode, SCE, STAR high dword 0x130008, valid flat DPL3
segments, no return faults, IRETQ restores sanitized flags and SYSRETQ
loads (R11 & 0x3c7fd7) | 2. Observation excludes hidden segment caches,
timing and kernel stack contents. -/
def iret (m : Frame) (p : Stack) : User :=
  let a := p.off + 16
  ⟨p.regs,m a,m (a+8),m (a+16),m (a+24),m (a+32)⟩

def sysret (m : Frame) (p : Stack) : User :=
  ⟨p.regs,p.regs rcx,35,(p.regs r11 &&& 0x3c7fd7) ||| 2,m (p.off+40),27⟩

def validate (s : Saved) (f : Frame) : Option User :=
  if ((f 136 ||| f 160) >>> 47) != 0 then none else
  let m := force f
  let p := restore m (carry s f)
  some (if p.cf then sysret m p else iret m p)

def dispatch (e f : Frame) := if f 144 = 35 then validate (snapshot e) f else none

def enter (f : Frame) (stale : Saved) := validate { stale with tag := 0 } f

theorem provenance (e f : Frame) (h : carry (snapshot e) f = true) :
    e 112 ≠ 15 ∧ e 120 = 256 ∧ f 120 = 256 ∧ e 136 = f 136 ∧
    e 136 = f 96 ∧ e 160 = f 160 ∧ e 152 = f 152 ∧ e 152 = clean (f 152) ∧
    e 152 = f 32 ∧ (e 152 &&& 0xfffffffffffff528) = 0 := by
  simp only [carry,snapshot,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
  split at h
  · simp at h
  · exact ⟨by assumption,h⟩

theorem enter_slow (s : Saved) (f : Frame) : carry {s with tag := 0} f = false := by
  simp [carry]

theorem safe_flags (x : W) : (clean x &&& 0x202) = 0x202 ∧
    (clean x &&& ~~~(0x250fd7 : W)) = 0 := by
  unfold clean
  constructor <;> rw [BitVec.and_or_distrib_right, BitVec.and_assoc] <;>
    simp

private theorem fastFlags (x : W) (h : (x &&& 0xfffffffffffff528) = 0)
    (b : x = clean x) : (x &&& 0x3c7fd7) ||| 2 = x := by
  unfold clean at b
  have drop : x &&& 0x10000 = 0 := by
    have e := congrArg (fun v : W => v &&& 0x10000) h
    rw [BitVec.and_assoc] at e
    exact e
  have keep : x &&& 0x250dd5 = x &&& (0x250dd5 &&& 0x3c7fd7) := by
    calc
      _ = x &&& ((0x250dd5 &&& 0x3c7fd7) ||| 0x10000) := by rfl
      _ = _ := by rw [BitVec.and_or_distrib_left, drop]; exact BitVec.or_zero
  rw [b, BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.or_assoc, ← keep]
  rfl

private theorem restored (f : Frame) (c : Bool) :
    restore (force f) c = Stack.mk 120 c (fun r => f (8 * r.ctorIdx)) := by
  obtain ⟨off, cf, regs, _⟩ := popped f c
  generalize restore (force f) c = p at off cf regs ⊢
  cases p
  simp only [Stack.mk.injEq]
  exact ⟨off, cf, funext regs⟩

theorem equivalent (s : Saved) (f : Frame) (h : carry s f = true) :
    sysret (force f) (restore (force f) true) = iret (force f) (restore (force f) true) := by
  simp [carry,force,and_assoc] at h
  obtain ⟨_,_,a,b,_,d,e,g,k⟩ := h
  have ip := b.symm.trans a
  have fl : (f 32 &&& 0x3c7fd7) ||| 2 = clean (f 152) := by
    rw [← d] at e
    rw [← g, ← d, ← e]
    exact fastFlags _ k e
  rw [restored]
  suffices ∀ (r : Reg → W), User.mk r (f 96) 35 ((f 32 &&& 0x3c7fd7) ||| 2) (f 160) 27 =
      User.mk r (f 136) 35 (clean (f 152)) (f 160) 27 from this (fun r => f (8 * r.ctorIdx))
  intro r
  rw [ip,fl]

private theorem low (x y : W) : ((x ||| y) >>> 47) = 0 ↔
    x < 0x800000000000 ∧ y < 0x800000000000 := by
  change ((x ||| y) >>> 47) = 0#64 ↔ _
  rw [BitVec.ushiftRight_or_distrib, BitVec.or_eq_zero_iff]
  simp [BitVec.lt_def, ← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow]
  <;> omega

def expected (f : Frame) : User :=
  ⟨fun r => f (8 * r.ctorIdx),f 136,35,clean (f 152),f 160,27⟩

theorem forced (f : Frame) (c : Bool) :
    iret (force f) (restore (force f) c) = expected f := by
  rw [restored]
  rfl

theorem validation (s : Saved) (f : Frame) : validate s f =
    if f 136 < 0x800000000000 ∧ f 160 < 0x800000000000 then some (expected f) else none := by
  unfold validate
  simp only [← low]
  by_cases a : ((f 136 ||| f 160) >>> 47) = 0
  · simp only [a, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
    rw [(popped f (carry s f)).2.1]
    cases h : carry s f with
    | false => exact congrArg some (forced f false)
    | true => exact congrArg some ((equivalent s f h).trans (forced f true))
  · rw [ite_eq_left (show (((f 136 ||| f 160) >>> 47) != 0) = true from bne_iff_ne.mpr a), ite_eq_right a]

theorem rejection (e f : Frame) : dispatch e f = none ↔
    f 144 ≠ 35 ∨ ¬ (f 136 < 0x800000000000 ∧ f 160 < 0x800000000000) := by
  unfold dispatch
  rw [validation]
  split <;> simp_all

end FormLang.Machine.TrapReturn
