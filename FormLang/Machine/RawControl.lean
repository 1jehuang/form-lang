import FormLang.Machine.Proc

namespace FormLang.Machine.RawControl
open Proc

/- Specialized basic blocks, with shared tails decoded independently. ELF text
   mapping and entry symbol binding are external. Zero denotes absent kFlush. -/
inductive Block where
  | idle | setGS | getGS | setFS | writeBase | getFS | clock | join
  | fault | root | invalidate | flush | switchRoot | save | load
  deriving DecidableEq

def blocks : List Block := [.idle,.setGS,.getGS,.setFS,.writeBase,.getFS,.clock,.join,
  .fault,.root,.invalidate,.flush,.switchRoot,.save,.load]

def switchPC (f : Nat) := if f = 0 then 0x100667 else f+3

def pc (i f : Nat) : Block → Nat
  | .idle => i
  | .setGS => i+4
  | .getGS => i+11
  | .setFS => i+20
  | .writeBase => i+25
  | .getFS => i+37
  | .clock => i+46
  | .join => i+48
  | .fault => i+56
  | .root => i+60
  | .invalidate => i+64
  | .flush => f
  | .switchRoot => switchPC f
  | .save => switchPC f+4
  | .load => switchPC f+9

def bytes : Block → Array UInt8
  | .idle => #[0xfb,0xf4,0xfa,0xc3]
  | .setGS => #[0xb9,1,1,0,0xc0,0xeb,14]
  | .getGS => #[0xb9,1,1,0,0xc0,15,0x32,0xeb,28]
  | .setFS => #[0xb9,0,1,0,0xc0]
  | .writeBase => #[0x89,0xf8,0x48,0x89,0xfa,0x48,0xc1,0xea,32,15,0x30,0xc3]
  | .getFS => #[0xb9,0,1,0,0xc0,15,0x32,0xeb,2]
  | .clock => #[15,0x31]
  | .join => #[0x48,0xc1,0xe2,32,0x48,9,0xd0,0xc3]
  | .fault => #[15,32,0xd0,0xc3]
  | .root => #[15,32,0xd8,0xc3]
  | .invalidate => #[15,1,0x3f,0xc3]
  | .flush => #[15,32,0xdf]
  | .switchRoot => #[15,34,0xdf,0xc3]
  | .save => #[0x48,15,0xae,7,0xc3]
  | .load => #[0x48,15,0xae,15,0xc3]

def fetch (f : Array UInt8) (a n : Nat) := f.extract (a-0xff000) (a-0xff000+n)

def check (f : Array UInt8) (i p : Nat) (b : Block) :=
  (b == .flush && p == 0) || fetch f (pc i p b) (bytes b).size == bytes b

def accept (f : Array UInt8) (idle flush : Nat) : Bool :=
  idle >= 0x100000 && (flush == 0 || flush >= 0x100000) && blocks.all (check f idle flush)

theorem decoded {f i p} (h : accept f i p = true) (b : Block)
    (live : b = .flush → p ≠ 0) : fetch f (pc i p b) (bytes b).size = bytes b := by
  simp only [accept, Bool.and_eq_true, List.all_eq_true] at h
  have k := h.2 b (by cases b <;> decide)
  simp [check] at k
  exact k.resolve_left (fun e => live e.1 e.2)

/-- All EB immediates are positive rel8. Also check fallthrough edges. -/
def edge (f : Array UInt8) (i p : Nat) (a b : Block) (d : Nat) : Prop :=
  let code := fetch f (pc i p a) (bytes a).size
  pc i p a + code.size + d = pc i p b ∧
    (d ≠ 0 → d < 128 ∧ code[code.size-1]? = some (UInt8.ofNat d))

theorem targets {f i p} (h : accept f i p = true) :
    edge f i p .setGS .writeBase 14 ∧ edge f i p .getGS .join 28 ∧
    edge f i p .getFS .join 2 ∧ edge f i p .setFS .writeBase 0 ∧
    edge f i p .clock .join 0 ∧ (p ≠ 0 → edge f i p .flush .switchRoot 0) := by
  unfold edge
  rw [decoded h .setGS (by simp), decoded h .getGS (by simp), decoded h .getFS (by simp),
    decoded h .setFS (by simp), decoded h .clock (by simp)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try solve | simp only [pc, Nat.add_assoc]; exact ⟨rfl, by decide⟩
  intro hp
  rw [decoded h .flush (fun _ => hp)]
  simp [pc, switchPC, hp, bytes]

/- Projected long-mode block semantics up to RET, not a general x86 decoder.
   Preconditions: CPL0, stable code, uninterrupted fault-free completion (idle
   separately below), valid stack/return mapping across root changes, canonical
   FS/active GS values, supported MSRs and TSC. No SWAPGS between paired calls.
   No guarantees on arithmetic flags, timing, page walks or other cores. -/
def lo (x : Word) := x.toUInt32.toUInt64
def hi (x : Word) := x >>> 32
def pack (a d : Word) := a ||| (d <<< 32)

theorem halves (x : Word) : pack (lo x) (hi x) = x ∧ lo (hi x) = hi x := by
  unfold pack lo hi
  have hx := UInt64.toNat_lt x
  constructor <;> apply UInt64.toNat_inj.mp <;> simp [Nat.shiftRight_eq_div_pow]
  · have hb : (x.toNat / 4294967296) <<< 32 < 18446744073709551616 := by
      rw [Nat.shiftLeft_eq]; omega
    rw [Nat.mod_eq_of_lt hb, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide : 0 < 2^32)), Nat.shiftLeft_eq]
    omega
  · omega

/-- Local current non-global translations only. PCIDE off, stable legal CR3
    readback, canonical INVLPG operand. `keep` permits arbitrary extra eviction.
    Instant of invalidation before any refill, not a later occupancy claim. -/
structure Core where
  msr : Word → Word
  cr2 : Word
  cr3 : Word
  cached : Word → Bool
  ax : Word
  dx : Word
  cx : Word
  di : Word

def splitRead (s : Core) (x : Word) := {s with ax := lo x, dx := hi x}
def joinTail (s : Core) := {s with dx := s.dx <<< 32, ax := pack s.ax s.dx}
def writeTail (s : Core) :=
  let a := lo s.di
  let d := hi s.di
  {s with ax := a, dx := d, msr := fun r => if r = s.cx then pack (lo a) (lo d) else s.msr r}

def setBase (s : Core) (gs : Bool) :=
  writeTail {s with cx := if gs then 0xc0000101 else 0xc0000100}
def getBase (s : Core) (gs : Bool) :=
  let r := if gs then (0xc0000101 : Word) else 0xc0000100
  joinTail (splitRead {s with cx := r} (s.msr r))

theorem readBase (s : Core) (gs : Bool) :
    (getBase s gs).ax = s.msr (if gs then 0xc0000101 else 0xc0000100) := (halves _).1

theorem paired (s : Core) (gs : Bool) :
    let t := setBase s gs
    (getBase t gs).ax = s.di ∧ (getBase t (!gs)).ax = (getBase s (!gs)).ax ∧
    t.cr2 = s.cr2 ∧ t.cr3 = s.cr3 ∧ t.cached = s.cached ∧ t.dx = hi s.di := by
  have h : lo (lo s.di) = lo s.di := by
    unfold lo
    apply UInt64.toNat_inj.mp
    simp
  cases gs <;> simp [readBase, setBase, writeTail, h, (halves s.di).2, (halves s.di).1]

/-- Sample only, no serialization or monotonicity premise. -/
theorem clock (s : Core) (sample : Word) :
    (joinTail (splitRead s sample)).ax = sample := (halves _).1

def fault (s : Core) := {s with ax := s.cr2}
def root (s : Core) := {s with ax := s.cr3}
def invalidate (s : Core) (keep : Word → Bool) :=
  {s with cached := fun page => s.cached page && keep page && page != (s.di >>> 12)}
def switchRoot (s : Core) := {s with cr3 := s.di, cached := fun _ => false}
def flush (s : Core) := switchRoot {s with di := s.cr3}

theorem invalidated (s : Core) (keep : Word → Bool) (p : Word) :
    (invalidate s keep).cached (s.di >>> 12) = false ∧
    ((invalidate s keep).cached p = true → s.cached p = true ∧ p ≠ s.di >>> 12) ∧
    (invalidate s keep).cr3 = s.cr3 := by simp [invalidate]; grind

theorem roots (s : Core) (p : Word) :
    (root (switchRoot s)).ax = s.di ∧ (root (flush s)).ax = s.cr3 ∧
    (fault (switchRoot s)).ax = s.cr2 ∧ (flush s).cached p = false ∧
    (switchRoot s).cached p = false ∧ (flush s).msr = s.msr := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Enter with IF clear. STI shadow through HLT. Only returning traces with
    transparent wake returning to CLI. No liveness or handler frame claim. -/
inductive IdleStep : (Bool × Bool) → (Bool × Bool) → Prop where
  | sti : IdleStep (false,false) (true,false)
  | halt : IdleStep (true,false) (true,true)
  | wake : IdleStep (true,true) (true,false)
  | cli : IdleStep (true,false) (false,false)

theorem idleTrace {a b c d : Bool × Bool}
    (h : IdleStep (false,false) a) (k : IdleStep a b) (halted : b.2 = true)
    (w : IdleStep b c) (r : IdleStep c d) (returns : d.2 = false) :
    b.1 = true ∧ d.1 = false := by
  cases h; cases k <;> cases halted <;> cases w <;> cases r <;> simp_all

/- FXSAVE64/FXRSTOR64 projection: MXCSR and XMM0..15 only, OSFXSR enabled,
   supported instructions, TS/EM clear, legal full restore image (including
   MXCSR), aligned private accessible 512-byte region, no aliases outside it.
   Other bytes inside (including x87, MXCSR_MASK, padding) are unobserved,
   not asserted preserved, zero or restored. No AVX upper-state guarantee. -/
abbrev tracked (n : Nat) := (24 ≤ n ∧ n < 28) ∨ (160 ≤ n ∧ n < 416)
abbrev Field := {n : Nat // tracked n}
abbrev FP := Field → UInt8

def save (m : RAM) (a : Word) (x : FP) (other : RAM) : RAM := fun b =>
  let n := (b-a).toNat
  if h : tracked n then x ⟨n,h⟩ else if n < 512 then other b else m b

def load (m : RAM) (a : Word) : FP := fun i => m (a + UInt64.ofNat i.val)

theorem saveFrame (m other : RAM) (a b : Word) (x : FP) (h : 512 ≤ (b-a).toNat) :
    save m a x other b = m b := by
  have k : ¬tracked (b-a).toNat := by unfold tracked; omega
  simp [save,k,Nat.not_lt.mpr h]

theorem roundtrip (m other : RAM) (a : Word) (x : FP) :
    load (save m a x other) a = x := by
  funext i
  obtain ⟨n,h⟩ := i
  have bound : n < 2^64 := by unfold tracked at h; omega
  have sub : a + UInt64.ofNat n - a = UInt64.ofNat n := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
  simp [load,save,sub,Nat.mod_eq_of_lt bound,h]

end FormLang.Machine.RawControl
