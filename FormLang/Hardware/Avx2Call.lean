import FormLang.Hardware.Avx2Leaf
import FormLang.Hardware.YmmMemory
import FormLang.Hardware.X86Leaf
import FormLang.RuntimeMemory

/-! SysV AMD64 psABI 1.0 §§3.2.1–3.2.3, normal near return in 64-bit user
mode. Fixed ordinary RAM translations, no interfering access or asynchronous
transfer, no CET shadow stack. The caller supplies exclusive output, an
initialized return slot and a canonical executable continuation. Immutable
mapped code, fetch and the caller's CALL are outside the leaf. The store
and the implicit return-address load are *inside* it. -/
namespace FormLang.Hardware.Avx2Leaf
open RegisterFile Avx2Logic LogicBlock MemoryAccess FormLang.Runtime

/-- Low canonical user addresses, end exclusive. -/
def limit : Nat := 2^47

/-- Caller-owned live regions for this invocation. No allocation, reuse or
free inside the leaf. No contiguous-physical-memory premise. -/
structure Frame where
  cpu : SysVLeaf.State
  env : Env
  ram : Ram
  outId : Nat
  stackId : Nat
  distinct : outId ≠ stackId
  entry : SysVLeaf.entry cpu
  outputBound : (cpu.reg .rdi).toNat + 32 ≤ limit
  stackBound : (cpu.reg .rsp).toNat + 8 < limit
  separate : (cpu.reg .rdi).toNat + 32 ≤ (cpu.reg .rsp).toNat ∨
    (cpu.reg .rsp).toNat + 8 ≤ (cpu.reg .rdi).toNat
  dst : List Nat
  slot : List Nat
  writeOK : resolve env .write (cpu.reg .rdi).toNat 32 = .ok dst
  readOK : resolve env .read (cpu.reg .rsp).toNat 8 = .ok slot
  unique : dst.Nodup
  slotUnique : slot.Nodup
  disjoint : ∀ p ∈ slot, p ∉ dst
  targetBound : MemoryAccess.decode ram slot < limit

namespace Frame

def target (f : Frame) := UInt64.ofNat (MemoryAccess.decode f.ram f.slot)

def output (f : Frame) : Memory.Attempt :=
  let a := (f.cpu.reg .rdi).toNat
  ⟨⟨f.outId, a, 32, true, false, true, false, fun _ => False⟩, f.outId, a, 32, 1, .write⟩

def pop (f : Frame) : Memory.Attempt :=
  let a := (f.cpu.reg .rsp).toNat
  ⟨⟨f.stackId, a, 8, true, true, false, false, fun q => a ≤ q ∧ q < a+8⟩,
    f.stackId, a, 8, 8, .read⟩

theorem output_valid (f : Frame) : Memory.Valid limit f.output := by
  simp [Memory.Valid,output,f.outputBound,Nat.mod_one]

theorem pop_valid (f : Frame) : Memory.Valid limit f.pop := by
  have aligned := f.entry.1
  have bound := f.stackBound
  simp [Memory.Valid,pop]; omega

/-- The same caller works for *every* possible register input, independently
of the candidate. This witness also exercises a misaligned output. -/
def sample : Frame where
  cpu := ⟨fun r => if r = .rsp then 0x5008 else 0x2001, 0x1000, false⟩
  env := ⟨limit,limit,fun a => some ⟨a,true,true,.ram⟩⟩
  ram a := if a = 0x5009 then 0x30 else 0
  outId := 0
  stackId := 1
  distinct := by decide
  entry := ⟨rfl,rfl⟩
  outputBound := by decide
  stackBound := by decide
  separate := .inl (by decide)
  dst := List.range' 0x2001 32
  slot := List.range' 0x5008 8
  writeOK := by rfl
  readOK := by rfl
  unique := List.nodup_range' ..
  slotUnique := List.nodup_range' ..
  disjoint := by
    intro p hs hd
    simp only [List.mem_range'_1] at hs hd
    omega
  targetBound := by decide

end Frame

structure Exit where
  cpu : SysVLeaf.State
  ram : Ram
  vec : Vectors

/-- Snapshot the source at the store, not after the suffix. -/
def Code.stored (c : Code) (s : Vectors) := c.pre.foldl effect s c.src

def Code.final (c : Code) (s : Vectors) := c.post.foldl effect (c.pre.foldl effect s)

def writeOutput (f : Frame) (v : Ymm) :=
  store f.env f.ram (f.cpu.reg .rdi).toNat 32 (YmmMemory.pack v)

def finish (f : Frame) (c : Code) (s : Vectors) : Except Error Exit := do
  let m ← writeOutput f (c.stored s)
  let cpu ← X86Leaf.returnValue f.env m f.cpu (f.cpu.reg .rax)
  return ⟨cpu,m,c.final s⟩

def invoke (features : Features) (bs : Bytes) (f : Frame) (s : Vectors) : Option Exit :=
  if enabled features then (Avx2Leaf.decode bs).bind fun c => (finish f c s).toOption
  else none

/-- Postcondition reads the physical bytes in virtual address order. It does
not use a cached copy of the source vector. -/
def negative (f : Frame) (t : Exit) := YmmMemory.unpack (MemoryAccess.decode t.ram f.dst)

def boundary (f : Frame) (t : Exit) :=
  SysVLeaf.returned f.cpu t.cpu f.target ∧
  (∀ r, r ≠ SysVLeaf.Gpr.rsp → t.cpu.reg r = f.cpu.reg r) ∧
  ∀ p, p ∉ f.dst → t.ram p = f.ram p

private theorem other_bytes (ps : List Nat) (m n : Ram) (same : ∀ p ∈ ps, m p = n p) :
    MemoryAccess.decode m ps = MemoryAccess.decode n ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [MemoryAccess.decode, MemoryAccess.decode, same p (by simp),
      ih (fun q h => same q (by simp [h]))]

theorem write_ok (f : Frame) (v : Ymm) :
    writeOutput f v = .ok (MemoryAccess.encode f.ram (YmmMemory.pack v) f.dst) := by
  unfold writeOutput store
  rw [f.writeOK]; rfl

/-- The implicit stack read still returns the *original* destination after
all 32 bytes have been written, including for noncontiguous translations. -/
theorem finish_ok (f : Frame) (c : Code) (s : Vectors) :
    ∃ t, finish f c s = .ok t ∧ boundary f t ∧ negative f t = c.stored s ∧ t.vec = c.final s := by
  let m := MemoryAccess.encode f.ram (YmmMemory.pack (c.stored s)) f.dst
  have frame : ∀ q, q ∉ f.dst → m q = f.ram q := encode_frame _ _ _
  have slot := other_bytes f.slot m f.ram (fun q h => frame q (f.disjoint q h))
  have ret : load f.env m (f.cpu.reg .rsp).toNat 8 = .ok (MemoryAccess.decode f.ram f.slot) := by
    unfold load; rw [f.readOK, ← slot]; rfl
  let cpu := SysVLeaf.finish f.cpu (f.cpu.reg .rax) f.target
  have done : X86Leaf.returnValue f.env m f.cpu (f.cpu.reg .rax) = .ok cpu := by
    unfold X86Leaf.returnValue; rw [ret]; rfl
  refine ⟨⟨cpu,m,c.final s⟩, ?_, ⟨(SysVLeaf.finish_ok _ _ _ f.entry).1, ?_, frame⟩,
    YmmMemory.readback _ _ _ ((resolve_ok_iff ..).mp f.writeOK).1 f.unique, rfl⟩
  · unfold finish; rw [write_ok]
    change (do let cpu ← X86Leaf.returnValue f.env m f.cpu (f.cpu.reg .rax)
               pure (Exit.mk cpu m (c.final s))) = _
    rw [done]; rfl
  · intro r h
    simp [cpu, SysVLeaf.finish,h]
    intro he; rw [he]

theorem invoke_ok (features : Features) (enabled' : enabled features = true)
    (bs : Bytes) (f : Frame) (s : Vectors) (c : Code) (ok : Avx2Leaf.decode bs = some c) :
    ∃ t, invoke features bs f s = some t ∧ boundary f t ∧ negative f t = c.stored s ∧
      t.vec = c.final s := by
  obtain ⟨t,h,rest⟩ := finish_ok f c s
  refine ⟨t,?_,rest⟩
  simp [invoke,enabled',ok,h,Except.toOption]

/-- All attempts, including an attempted store before its success is known.
The read is reached only after the store. No effects precede admission. -/
inductive Attempted (features : Features) (bs : Bytes) (f : Frame) (s : Vectors) :
    Memory.Attempt → Prop where
  | store (c : Code) (on : enabled features = true) (ok : Avx2Leaf.decode bs = some c) :
      Attempted features bs f s f.output
  | ret (c : Code) (on : enabled features = true) (ok : Avx2Leaf.decode bs = some c)
      (m : Ram) (wrote : writeOutput f (c.stored s) = .ok m) : Attempted features bs f s f.pop

theorem attempts_exact (features : Features) (on : enabled features = true)
    (bs : Bytes) (f : Frame) (s : Vectors) (e : Memory.Attempt) :
    Attempted features bs f s e ↔
      (∃ c, Avx2Leaf.decode bs = some c) ∧ (e = f.output ∨ e = f.pop) := by
  constructor
  · intro h
    cases h with
    | store c _ ok => exact ⟨⟨c,ok⟩,.inl rfl⟩
    | ret c _ ok _ _ => exact ⟨⟨c,ok⟩,.inr rfl⟩
  · rintro ⟨⟨c,ok⟩, rfl|rfl⟩
    · exact .store c on ok
    · exact .ret c on ok _ (write_ok _ _)

theorem safe {features : Features} {bs : Bytes} {f : Frame} {s : Vectors} {e : Memory.Attempt}
    (h : Attempted features bs f s e) : Memory.Valid limit e := by
  cases h with
  | store => exact f.output_valid
  | ret => exact f.pop_valid

end FormLang.Hardware.Avx2Leaf
