import Std

namespace FormLang.Machine.BootPages

/-- Aligned dwords indexed by byte address. Only aligned cells are accessed. -/
abbrev RAM := Nat → Nat
abbrev Entry := Nat × Nat
abbrev direct : Nat := 0xffff800000000000

def ZeroBSS (m : RAM) := ∀ a, 0x124000 ≤ a → a < 0x12d000 → a % 4 = 0 → m a = 0

def put (m : RAM) (a x : Nat) : RAM := fun b => if b = a then x else m b
def read (m : RAM) (a : Nat) : Entry := (m a, m (a+4))
def store (m : RAM) (a : Nat) (e : Entry) := put (put m a e.1) (a+4) e.2

/-- Entry.form 12-24, addresses from readelf -s form-kernel.elf. -/
def setup (m : RAM) : RAM :=
  let m := put m 0x124000 0x125007
  let m := put m 0x125000 0x126007
  let m := put m 0x126000 0x12b003
  let m := put m 0x126008 0x12c003
  let m := put m 0x124800 0x127003
  let m := put m 0x127000 0x128003
  let m := put m 0x127008 0x129003
  let m := put m 0x127010 0x12a003
  store (store m 0x128000 (0x12b003,0x80000000)) 0x128008 (0x12c003,0x80000000)

/-- Unroll LOOP by trip count. At iteration i, EDI = base + 8*i,
ECX = count - i. CLD and ordinary mov stores use increasing addresses. -/
def loop (m : RAM) (base : Nat) (body : Nat → Entry) : Nat → RAM
  | 0 => m
  | n+1 => store (loop m base body n) (base+8*n) (body n)

theorem frame (m : RAM) (b a : Nat) (f : Nat → Entry) (n : Nat)
    (h : a+8 ≤ b ∨ b+8*n ≤ a) : read (loop m b f n) a = read m a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih (by omega)]
    simp [loop, read, store, put, show a ≠ b+8*n by omega,
      show a ≠ b+8*n+4 by omega, show a+4 ≠ b+8*n by omega]

theorem written (m : RAM) (b i : Nat) (f : Nat → Entry) (n : Nat) (h : i < n) :
    read (loop m b f n) (b+8*i) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst i; simp [loop, read, store, put]
    · rw [← ih (by omega)]
      simp [loop, read, store, put, show 8*i ≠ 8*n by omega,
        show b+8*i ≠ b+8*n+4 by omega, show b+8*i+4 ≠ b+8*n by omega]

/-- ESI starts at zero and advances by 4096. Bit 1 is clear in ESI+1,
so OR 2 adds two. The two thresholds are __fk_ro and __fk_rw. -/
def leaf (i : Nat) : Entry :=
  let s := 4096*i
  if s < 0x100000 then (s+1,0x80000000)
  else if s < 0x121000 then (s+1,0)
  else if s < 0x122000 then (s+1,0x80000000)
  else (s+3,0x80000000)

def large (i : Nat) : Entry := (0x400083+0x200000*i,0x80000000)

theorem registers_fit (i : Nat) :
    (i ≤ 1024 → 4096*i+3 < 2^32 ∧ 0x12b000+8*i ≤ 0x12d000) ∧
    (i ≤ 1534 → 0x400083+0x200000*i < 2^32 ∧ 0x128010+8*i ≤ 0x12b000) := by omega

def init (m : RAM) := loop (loop (setup m) 0x12b000 leaf 1024) 0x128010 large 1534

theorem smallRead (m : RAM) (i : Nat) (h : i < 1024) :
    read (init m) (0x12b000+8*i) = leaf i := by
  unfold init
  rw [frame _ _ _ _ _ (by omega), written _ _ _ _ _ h]

theorem largeRead (m : RAM) (i : Nat) (h : i < 1534) :
    read (init m) (0x128010+8*i) = large i := written _ _ _ _ _ h

private theorem r124000 {m : RAM} (z : ZeroBSS m) :
    read (init m) 0x124000 = (0x125007,0) := by
  unfold init
  rw [frame _ _ _ _ _ (by omega), frame _ _ _ _ _ (by omega)]
  simp [read, setup, store, put, z 1196036 (by decide) (by decide) (by decide)]

private theorem r125000 {m : RAM} (z : ZeroBSS m) :
    read (init m) 0x125000 = (0x126007,0) := by
  unfold init
  rw [frame _ _ _ _ _ (by omega), frame _ _ _ _ _ (by omega)]
  simp [read, setup, store, put, z 1200132 (by decide) (by decide) (by decide)]

private theorem r126000 {m : RAM} (z : ZeroBSS m) :
    read (init m) 0x126000 = (0x12b003,0) := by
  unfold init
  rw [frame _ _ _ _ _ (by omega), frame _ _ _ _ _ (by omega)]
  simp [read, setup, store, put, z 1204228 (by decide) (by decide) (by decide)]

private theorem r126008 {m : RAM} (z : ZeroBSS m) :
    read (init m) 0x126008 = (0x12c003,0) := by
  unfold init
  rw [frame _ _ _ _ _ (by omega), frame _ _ _ _ _ (by omega)]
  simp [read, setup, store, put, z 1204236 (by decide) (by decide) (by decide)]

private theorem r124800 {m : RAM} (z : ZeroBSS m) :
    read (init m) 0x124800 = (0x127003,0) := by
  unfold init
  rw [frame _ _ _ _ _ (by omega), frame _ _ _ _ _ (by omega)]
  simp [read, setup, store, put, z 1198084 (by decide) (by decide) (by decide)]

private theorem r127000 {m : RAM} (z : ZeroBSS m) :
    read (init m) 0x127000 = (0x128003,0) := by
  unfold init
  rw [frame _ _ _ _ _ (by omega), frame _ _ _ _ _ (by omega)]
  simp [read, setup, store, put, z 1208324 (by decide) (by decide) (by decide)]

private theorem r127008 {m : RAM} (z : ZeroBSS m) :
    read (init m) 0x127008 = (0x129003,0) := by
  unfold init
  rw [frame _ _ _ _ _ (by omega), frame _ _ _ _ _ (by omega)]
  simp [read, setup, store, put, z 1208332 (by decide) (by decide) (by decide)]

private theorem r127010 {m : RAM} (z : ZeroBSS m) :
    read (init m) 0x127010 = (0x12a003,0) := by
  unfold init
  rw [frame _ _ _ _ _ (by omega), frame _ _ _ _ _ (by omega)]
  simp [read, setup, store, put, z 1208340 (by decide) (by decide) (by decide)]

private theorem r128000 {m : RAM}  :
    read (init m) 0x128000 = (0x12b003,2147483648) := by
  unfold init
  rw [frame _ _ _ _ _ (by omega), frame _ _ _ _ _ (by omega)]
  simp [read, setup, store, put]

private theorem r128008 {m : RAM}  :
    read (init m) 0x128008 = (0x12c003,2147483648) := by
  unfold init
  rw [frame _ _ _ _ _ (by omega), frame _ _ _ _ _ (by omega)]
  simp [read, setup, store, put]

structure Mapping where
  physical : Nat
  present : Prop
  writable : Prop
  user : Prop
  executable : Prop

/-- Four-level, NXE enabled, canonical inputs and valid entries with physical
addresses below 4 GiB. Report page permissions (WP enabled), not TLB state.
Physical field is meaningful only for present translations. -/
def base (e : Entry) := e.1 / 4096 * 4096

def through (e : Entry) (p : Mapping) : Mapping :=
  ⟨p.physical, e.1 % 2 = 1 ∧ p.present, e.1 / 2 % 2 = 1 ∧ p.writable,
   e.1 / 4 % 2 = 1 ∧ p.user, e.2 < 0x80000000 ∧ p.executable⟩

def finish (e : Entry) (size a : Nat) :=
  through e ⟨e.1 / size * size + a % size, True, True, True, True⟩

def directory (m : RAM) (d : Entry) (a : Nat) :=
  if d.1 / 128 % 2 = 1 then finish d 2097152 a
  else through d (finish (read m (base d + 8*(a/4096%512))) 4096 a)

def walk (m : RAM) (a : Nat) :=
  let r := read m (0x124000 + 8*(a/549755813888%512))
  let p := read m (base r + 8*(a/1073741824%512))
  let d := read m (base p + 8*(a/2097152%512))
  through r (through p (directory m d a))

private theorem leafResult (a v : Nat) (off : v%4096 = a%4096) :
    finish (leaf (a/4096)) 4096 v =
      ⟨a, True, 0x122000 ≤ a, False, 0x100000 ≤ a ∧ a < 0x121000⟩ := by
  unfold leaf
  dsimp only
  (repeat' split) <;> simp [finish, through, off] <;> omega

theorem identity {m : RAM} (z : ZeroBSS m) (a : Nat) (h : a < 4194304) :
    walk (init m) a = ⟨a, True, 0x122000 ≤ a, False, 0x100000 ≤ a ∧ a < 0x121000⟩ := by
  have r := r124000 z
  have p := r125000 z
  have d := r126000 z
  have e := r126008 z
  by_cases t : a < 2097152
  · simp [walk, base, directory, show a/549755813888%512 = 0 by omega,
      show a/1073741824%512 = 0 by omega, show a/2097152%512 = 0 by omega, r,p,d]
    rw [show 1224704 + 8*(a/4096%512) = 0x12b000+8*(a/4096) by omega,
      smallRead _ _ (by omega), leafResult a a rfl]
    simp [through]
  · simp [walk, base, directory, show a/549755813888%512 = 0 by omega,
      show a/1073741824%512 = 0 by omega, show a/2097152%512 = 1 by omega, r,p,e]
    rw [show 1228800 + 8*(a/4096%512) = 0x12b000+8*(a/4096) by omega,
      smallRead _ _ (by omega), leafResult a a rfl]
    simp [through]

private theorem directDir (m : RAM) (a : Nat) (h : a < 3221225472) :
    directory (init m) (read (init m) (0x128000+8*(a/2097152))) (direct+a) =
      ⟨a, True, 0x122000 ≤ a, False, False⟩ := by
  unfold direct
  by_cases t : a < 4194304
  · by_cases u : a < 2097152
    · rw [show a/2097152 = 0 by omega]
      simp [r128000, directory, base]
      rw [show 1224704 + 8*((18446603336221196288+a)/4096%512) = 0x12b000+8*(a/4096) by omega,
        smallRead _ _ (by omega), leafResult a _ (by omega)]
      simp [through]
    · rw [show a/2097152 = 1 by omega]
      simp [r128008, directory, base]
      rw [show 1228800 + 8*((18446603336221196288+a)/4096%512) = 0x12b000+8*(a/4096) by omega,
        smallRead _ _ (by omega), leafResult a _ (by omega)]
      simp [through]
  · rw [show 0x128000+8*(a/2097152) = 0x128010+8*(a/2097152-2) by omega,
      largeRead _ _ (by omega)]
    have ps : (0x400083+0x200000*(a/2097152-2))/128%2 = 1 := by omega
    simp [directory, large, ps, finish, through] <;> omega

theorem aliasMap {m : RAM} (z : ZeroBSS m) (a : Nat) (h : a < 3221225472) :
    walk (init m) (direct+a) = ⟨a, True, 0x122000 ≤ a, False, False⟩ := by
  have r : (direct+a)/549755813888%512 = 256 := by unfold direct; omega
  have w := directDir m a h
  unfold direct at *
  by_cases t : a < 1073741824
  · simp [walk, base, r, r124800 z, show (18446603336221196288+a)/1073741824%512 = 0 by omega, r127000 z]
    rw [show 1212416 + 8*((18446603336221196288+a)/2097152%512) = 0x128000+8*(a/2097152) by omega, w]
    simp [through]
  by_cases u : a < 2147483648
  · simp [walk, base, r, r124800 z, show (18446603336221196288+a)/1073741824%512 = 1 by omega, r127008 z]
    rw [show 1216512 + 8*((18446603336221196288+a)/2097152%512) = 0x128000+8*(a/2097152) by omega, w]
    simp [through]
  · simp [walk, base, r, r124800 z, show (18446603336221196288+a)/1073741824%512 = 2 by omega, r127010 z]
    rw [show 1220608 + 8*((18446603336221196288+a)/2097152%512) = 0x128000+8*(a/2097152) by omega, w]
    simp [through]

theorem text {m : RAM} (z : ZeroBSS m) (a : Nat) (lo : 0x100000 ≤ a) (hi : a < 0x121000) :
    walk (init m) a = ⟨a,True,False,False,True⟩ ∧
    walk (init m) (direct+a) = ⟨a,True,False,False,False⟩ := by
  rw [identity z a (by omega), aliasMap z a (by omega)]
  simp [lo, hi, show ¬ 0x122000 ≤ a by omega]

end FormLang.Machine.BootPages
