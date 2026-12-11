import Std

/-!
# G12: opaque XSAVE area with a save/restore round trip

Kernel need (framekernel gap G12): `xstate` and `context` use
`XSAVE`/`XSAVEC`/`XRSTOR` (and `FXSAVE` on old parts) to switch extended
register state. The kernel must not depend on the area's layout, which is
CPUID-determined (leaf 0DH) and differs between standard and compacted forms.

Specification source: Intel SDM (Order No. 325462, rev. 084 or later), Vol. 1
ch. 13 (XSAVE feature set: 13.4 area layout, 13.6 init optimization, 13.7-13.8
XSAVE/XRSTOR operation), Vol. 2 `XSAVE`, `XSAVEC`, `XRSTOR`, `FXSAVE`.

Model. The area is **opaque**: a `Layout` gives its size (a function of the
requested-feature bitmap RFBM, so both the standard form and the compacted
`XSAVEC` form fit), an encoder `wr` and a decoder `rd`, constrained only by two
laws taken from the SDM:

* `rd_wr`: decoding what was just saved yields, for every requested enabled
  component, either the saved value or "init" (XSTATE_BV bit clear) when the
  component was in its init state (the init optimization, SDM 13.6).
* `rd_local`: decoding reads only the `size rfbm` bytes of the area.

Everything else (byte layout, header encoding, XCOMP_BV, what is written for
components outside RFBM) is left open: every theorem holds for **every**
layout satisfying the laws. `toy` shows the laws are satisfiable.

Memory is byte-addressed (`Nat → Nat`). Alignment: the area must be 64-byte
aligned or the instruction raises #GP (modelled as `none`). XRSTOR #GP on a
malformed header is `rd = none`.

Results (proved):

* `xsave_frame`: XSAVE changes only `[base, base + size rfbm)` and no register.
* `xrstor_frame`: XRSTOR changes no memory and no component outside RFBM.
* `roundtrip`: XSAVE, then **any** code that does not write the
  area (XCR0 is fixed by the layout), then XRSTOR with the same mask: every requested enabled component gets
  its saved value back; others keep whatever the intermediate code left.
* `switch_roundtrip`: two threads with disjoint areas; A is saved, B restored,
  B runs (anything not touching A's area), B saved, A restored: A's requested
  components are exactly as before.
* `corrupt_breaks`: writing one byte inside the area between save and restore
  changes the restored state (on `toy`), so the no-write precondition is
  necessary. `misaligned_gp`: a misaligned area faults.
-/

set_option linter.deprecated false

namespace FormLang.Experiments.X86Xsave

/-- A CPUID-determined XSAVE layout for component values of type `V`. -/
structure Layout (V : Type) where
  xcr0 : Nat → Bool
  size : (Nat → Bool) → Nat
  init : Nat → V
  wr : (Nat → Bool) → (Nat → V) → (Nat → Nat) → (Nat → Nat)
  rd : (Nat → Bool) → (Nat → Nat) → Option (Nat → Option V)
  rd_wr : ∀ m xs old, ∃ f, rd m (wr m xs old) = some f ∧
    ∀ i, m i = true → xcr0 i = true → f i = some (xs i) ∨ (f i = none ∧ xs i = init i)
  rd_local : ∀ m a b, (∀ o, o < size m → a o = b o) → rd m a = rd m b

variable {V : Type}

structure XSt (V : Type) where
  xs : Nat → V
  mem : Nat → Nat

def rfbm (L : Layout V) (mask : Nat → Bool) : Nat → Bool := fun i => L.xcr0 i && mask i

def readArea (mem : Nat → Nat) (base : Nat) : Nat → Nat := fun o => mem (base + o)

def writeArea (mem : Nat → Nat) (base n : Nat) (ar : Nat → Nat) : Nat → Nat := fun a =>
  if base ≤ a ∧ a < base + n then ar (a - base) else mem a

def xsave (L : Layout V) (base : Nat) (mask : Nat → Bool) (s : XSt V) : Option (XSt V) :=
  if base % 64 = 0 then
    let m := rfbm L mask
    some { s with mem := writeArea s.mem base (L.size m) (L.wr m s.xs (readArea s.mem base)) }
  else none

def xrstor (L : Layout V) (base : Nat) (mask : Nat → Bool) (s : XSt V) : Option (XSt V) :=
  if base % 64 = 0 then
    let m := rfbm L mask
    match L.rd m (readArea s.mem base) with
    | none => none
    | some f => some { s with xs := fun i => if m i then (f i).getD (L.init i) else s.xs i }
  else none

theorem misaligned_gp (L : Layout V) (base : Nat) (mask) (s : XSt V) (h : base % 64 ≠ 0) :
    xsave L base mask s = none ∧ xrstor L base mask s = none := by
  simp [xsave, xrstor, h]

theorem xsave_frame (L : Layout V) (base : Nat) (mask) (s s' : XSt V)
    (h : xsave L base mask s = some s') :
    s'.xs = s.xs ∧ ∀ a, (a < base ∨ base + L.size (rfbm L mask) ≤ a) → s'.mem a = s.mem a := by
  unfold xsave at h
  split at h
  · cases h
    refine ⟨rfl, fun a ha => ?_⟩
    simp only [writeArea]; rw [if_neg (by omega)]
  · cases h

theorem xrstor_frame (L : Layout V) (base : Nat) (mask) (s s' : XSt V)
    (h : xrstor L base mask s = some s') :
    s'.mem = s.mem ∧ ∀ i, rfbm L mask i = false → s'.xs i = s.xs i := by
  unfold xrstor at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · cases h; exact ⟨rfl, fun i hi => by simp [hi]⟩
  · cases h

/-- Reading back an area that was just written sees exactly the encoder's
output on the first `n` bytes. -/
theorem read_write (mem : Nat → Nat) (base n : Nat) (ar : Nat → Nat) :
    ∀ o, o < n → readArea (writeArea mem base n ar) base o = ar o := by
  intro o ho
  simp only [readArea, writeArea]; rw [if_pos (by omega)]; congr 1; omega

/-- **Round trip, partial intermediate code.** Save; then any step `mid`
(which may fault) that does not write the area's bytes; then restore with the
same mask. Whenever `mid` finishes, the restore succeeds, every requested
enabled component gets its saved value back, and nothing else changes. -/
theorem roundtrip' (L : Layout V) (base : Nat) (mask : Nat → Bool) (mid : XSt V → Option (XSt V))
    (s : XSt V) (hal : base % 64 = 0) :
    ∃ s1, xsave L base mask s = some s1 ∧ ∀ t, mid s1 = some t →
      (∀ a, base ≤ a → a < base + L.size (rfbm L mask) → t.mem a = s1.mem a) →
      ∃ s2, xrstor L base mask t = some s2 ∧
        (∀ i, rfbm L mask i = true → s2.xs i = s.xs i) ∧
        (∀ i, rfbm L mask i = false → s2.xs i = t.xs i) ∧ s2.mem = t.mem := by
  let m := rfbm L mask
  let ar := L.wr m s.xs (readArea s.mem base)
  let s1 : XSt V := { s with mem := writeArea s.mem base (L.size m) ar }
  refine ⟨s1, by simp [xsave, hal, s1, ar, m], fun t _ hmid => ?_⟩
  obtain ⟨f, hf, hfi⟩ := L.rd_wr m s.xs (readArea s.mem base)
  have hloc : L.rd m (readArea t.mem base) = some f := by
    rw [← hf]
    apply L.rd_local
    intro o ho
    have ho' : o < L.size (rfbm L mask) := ho
    simp only [readArea]
    rw [hmid (base + o) (by omega) (by omega)]
    exact read_write s.mem base (L.size m) ar o ho
  refine ⟨{ t with xs := fun i => if m i then (f i).getD (L.init i) else t.xs i }, ?_, ?_, ?_, rfl⟩
  · simp only [xrstor, hal, if_true]; rw [hloc]
  · intro i hi
    have hx : L.xcr0 i = true := by simp [rfbm] at hi; exact hi.1
    simp only [m, hi, if_true]
    rcases hfi i hi hx with h | ⟨h, h'⟩
    · simp [h]
    · simp [h, h']
  · intro i hi; simp [m, hi]

/-- **Round trip** with total intermediate code that keeps the area. -/
theorem roundtrip (L : Layout V) (base : Nat) (mask : Nat → Bool) (mid : XSt V → XSt V)
    (hmid : ∀ t a, base ≤ a → a < base + L.size (rfbm L mask) → (mid t).mem a = t.mem a)
    (s : XSt V) (hal : base % 64 = 0) :
    ∃ s1 s2, xsave L base mask s = some s1 ∧ xrstor L base mask (mid s1) = some s2 ∧
      (∀ i, rfbm L mask i = true → s2.xs i = s.xs i) ∧
      (∀ i, rfbm L mask i = false → s2.xs i = (mid s1).xs i) ∧ s2.mem = (mid s1).mem := by
  obtain ⟨s1, h1, k⟩ := roundtrip' L base mask (fun t => some (mid t)) s hal
  obtain ⟨s2, h2, p⟩ := k (mid s1) rfl (hmid s1)
  exact ⟨s1, s2, h1, h2, p⟩

/-- **Context switch.** Thread A is saved to area `a`; then B is restored from a
disjoint area `b`, runs any code `run` that does not write A's area, and is
saved back to `b`. Whenever that B part finishes (B's own area may be
malformed, then it faults and A is never resumed), restoring A succeeds and
A's requested components are exactly as before. -/
theorem switch_roundtrip (L : Layout V) (a b : Nat) (mask : Nat → Bool)
    (hal : a % 64 = 0)
    (hd : a + L.size (rfbm L mask) ≤ b ∨ b + L.size (rfbm L mask) ≤ a)
    (run : XSt V → XSt V)
    (hrun : ∀ t x, a ≤ x → x < a + L.size (rfbm L mask) → (run t).mem x = t.mem x)
    (s : XSt V) :
    ∃ s1, xsave L a mask s = some s1 ∧
      ∀ t, ((xrstor L b mask s1).bind (fun u => xsave L b mask (run u))) = some t →
        ∃ fin, xrstor L a mask t = some fin ∧ ∀ i, rfbm L mask i = true → fin.xs i = s.xs i := by
  obtain ⟨s1, h1, k⟩ := roundtrip' L a mask
    (fun s1 => (xrstor L b mask s1).bind (fun u => xsave L b mask (run u))) s hal
  refine ⟨s1, h1, fun t ht => ?_⟩
  have keep : ∀ x, a ≤ x → x < a + L.size (rfbm L mask) → t.mem x = s1.mem x := by
    intro x h1x h2x
    cases hr : xrstor L b mask s1 with
    | none => rw [hr] at ht; cases ht
    | some u =>
      rw [hr] at ht
      simp only [Option.bind_some] at ht
      rw [(xsave_frame L b mask _ _ ht).2 x (by omega), hrun u x h1x h2x,
        (xrstor_frame L b mask _ _ hr).1]
  obtain ⟨fin, hf, p, -⟩ := k t ht keep
  exact ⟨fin, hf, p⟩

/-! ## The laws are satisfiable, and the no-write precondition is necessary -/

/-- A toy 4-component layout: byte `i` holds component `i` plus one, `0` means
init (XSTATE_BV bit clear). Fixed size 4, all components enabled. -/
def toy : Layout Nat where
  xcr0 := fun i => decide (i < 4)
  size := fun _ => 4
  init := fun _ => 0
  wr := fun m xs old o => if m o = true ∧ o < 4 then xs o + 1 else old o
  rd := fun _ ar => some (fun i => if i < 4 ∧ ar i ≠ 0 then some (ar i - 1) else none)
  rd_wr := by
    intro m xs old
    refine ⟨_, rfl, fun i hm hx => ?_⟩
    have : i < 4 := by simpa using hx
    left; simp [hm, this]
  rd_local := by
    intro m a b h
    have e : ∀ i, (i < 4 ∧ a i ≠ 0) = (i < 4 ∧ b i ≠ 0) := by
      intro i; by_cases hi : i < 4 <;> simp [hi, h i]
    simp only [Option.some.injEq]
    funext i
    by_cases hi : i < 4
    · simp [hi, h i hi]
    · simp [hi]

def all : Nat → Bool := fun _ => true

def x0 : XSt Nat := ⟨fun i => i + 7, fun _ => 0⟩

/-- Overwrite byte 0. -/
def poke (t : XSt Nat) : XSt Nat := ⟨t.xs, fun a => if a = 0 then 100 else t.mem a⟩

/-- **Corruption breaks the round trip.** On `toy`, writing one byte of the
area between save and restore changes the restored component 0. -/
theorem corrupt_breaks :
    ((xsave toy 0 all x0).bind (fun t => xrstor toy 0 all (poke t))).map (fun t => t.xs 0) = some 99 ∧ x0.xs 0 = 7 := by
  refine ⟨?_, rfl⟩
  simp [xsave, xrstor, toy, rfbm, all, writeArea, readArea, poke]

/-- `FXSAVE`-like instance check: any layout restricted to x87+SSE (`xcr0 =
{0,1}`) with a fixed 512-byte size gets the round trip from `roundtrip`; the
size only enters through the frame hypothesis. -/
example (L : Layout V) (h : L.size = fun _ => 512) (mid : XSt V → XSt V)
    (hmid : ∀ t a, a < 512 → (mid t).mem (4096 + a) = t.mem (4096 + a)) (s : XSt V) :
    ∃ s1 s2, xsave L 4096 all s = some s1 ∧ xrstor L 4096 all (mid s1) = some s2 ∧
      ∀ i, rfbm L all i = true → s2.xs i = s.xs i := by
  obtain ⟨s1, s2, h1, h2, p, -⟩ := roundtrip L 4096 all mid (fun t a h1 h2 => by
    have := hmid t (a - 4096) (by simp only [h] at h2; omega)
    rwa [show 4096 + (a - 4096) = a by omega] at this) s (by decide)
  exact ⟨s1, s2, h1, h2, p⟩

end FormLang.Experiments.X86Xsave
