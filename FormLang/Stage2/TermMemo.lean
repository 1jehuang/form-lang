import FormLang.Isa

/-!
# Word-level rewrite memo in `bootstrap/term.form`

The table is not a finite map assumed to have correct operations. We use the
six-word physical stride, the eight conditional subtractions, the four ordered
key tests, and `Isa.upd` on the same memory as the heap and continuations.
Only the first word of each slot is cleared. All other words can be hostile.
The model is sequential, at named-program level (Nat words, not a claim about
the assembler or RV64). Arithmetic on addresses fits the hosted word window.
-/
namespace FormLang.Stage2.TermMemo
open Isa

abbrev Mem := Nat → Nat
abbrev capacity : Nat := 2333334
abbrev slots : Nat := 16384

def addr (i : Nat) := 2600000 + 6 * i
def slot (i : Nat) := 2500100 + 6 * i

theorem alloc_iff (i : Nat) : addr i < 16600000 ↔ i < capacity := by
  unfold addr capacity; omega

theorem addr_range {i : Nat} (hi : i < capacity) :
    2600000 ≤ addr i ∧ addr i + 5 ≤ 16600003 ∧ addr i + 5 < 16777216 := by
  unfold addr; unfold capacity at hi; omega

theorem slot_range {i : Nat} (hi : i < slots) :
    2500100 ≤ slot i ∧ slot i + 5 < 2598404 ∧ slot i + 5 < 2600000 := by
  unfold slot; unfold slots at hi; omega

def Ptr (n p : Nat) : Prop := ∃ i, i < n ∧ i < capacity ∧ p = addr i

theorem Ptr.mono {n n' p} (hp : Ptr n p) (le : n ≤ n') : Ptr n' p := by
  obtain ⟨i, hi, cap, rfl⟩ := hp
  exact ⟨i, Nat.lt_of_lt_of_le hi le, cap, rfl⟩

theorem Ptr.range {n p} (hp : Ptr n p) : 2600000 ≤ p ∧ p + 5 ≤ 16600003 := by
  obtain ⟨_, _, cap, rfl⟩ := hp
  exact ⟨(addr_range cap).1, (addr_range cap).2.1⟩

/-- `below128` down through `below1`, in that order. -/
def below (x d : Nat) := if x < d then x else x - d

def ladder (x : Nat) :=
  let x := below x 12582912
  let x := below x 6291456
  let x := below x 3145728
  let x := below x 1572864
  let x := below x 786432
  let x := below x 393216
  let x := below x 196608
  below x 98304

def index (p : Nat) := ladder (p - 2600000) + 2500100

private theorem halve {x d : Nat} (lt : x < 2*d) (div : 98304 ∣ d) :
    below x d < d ∧ below x d % 98304 = x % 98304 := by
  have step : below x d = x % d := by
    unfold below
    split
    · exact (Nat.mod_eq_of_lt ‹_›).symm
    · rw [Nat.mod_eq_sub_mod (by omega : d ≤ x), Nat.mod_eq_of_lt (by omega : x - d < d)]
  rw [step]
  exact ⟨Nat.mod_lt x (by omega), Nat.mod_mod_of_dvd x div⟩

theorem ladder_eq {x : Nat} (lt : x < 25165824) : ladder x = x % 98304 := by
  have a := halve (x := x) (d := 12582912) lt (by decide)
  have b := halve (d := 6291456) a.1 (by decide)
  have c := halve (d := 3145728) b.1 (by decide)
  have d := halve (d := 1572864) c.1 (by decide)
  have e := halve (d := 786432) d.1 (by decide)
  have f := halve (d := 393216) e.1 (by decide)
  have g := halve (d := 196608) f.1 (by decide)
  have h := halve (d := 98304) g.1 (by decide)
  exact (Nat.mod_eq_of_lt h.1).symm.trans (h.2.trans (g.2.trans (f.2.trans
    (e.2.trans (d.2.trans (c.2.trans (b.2.trans a.2)))))))

theorem index_eq {i} (hi : i < capacity) : index (addr i) = slot (i % slots) := by
  unfold index addr slot
  rw [Nat.add_sub_cancel_left, ladder_eq (by unfold capacity at hi; omega), Nat.add_comm]
  exact congrArg (2500100 + ·) (Nat.mul_mod_mul_left 6 i slots)

def Aligned (p : Nat) : Prop := ∃ i, i < slots ∧ p = slot i

theorem Ptr.aligned {n p} (h : Ptr n p) : Aligned (index p) := by
  obtain ⟨i, _, cap, rfl⟩ := h
  exact ⟨i % slots, Nat.mod_lt _ (by decide), index_eq cap⟩

theorem Aligned.range {p} (h : Aligned p) : 2500100 ≤ p ∧ p + 5 < 2598404 := by
  obtain ⟨_, h, rfl⟩ := h
  exact ⟨(slot_range h).1, (slot_range h).2.1⟩

theorem Aligned.apart {p q} (hp : Aligned p) (hq : Aligned q) (ne : p ≠ q) :
    p + 5 < q ∨ q + 5 < p := by
  obtain ⟨i, _, rfl⟩ := hp
  obtain ⟨j, _, rfl⟩ := hq
  unfold slot at *; omega

theorem collision_iff {i j} (hi : i < capacity) (hj : j < capacity) :
    index (addr i) = index (addr j) ↔ i % slots = j % slots := by
  rw [index_eq hi, index_eq hj]; unfold slot; omega

@[ext] structure Key where
  node : Nat
  sub : Nat
  cut : Nat
  lift : Nat
  deriving DecidableEq

/-- Both substitution and lifting use all four fields. In particular `lift`
is not assumed zero in substitution mode. -/
structure Key.Valid (x : Key) (n : Nat) : Prop where
  node : Ptr n x.node
  sub : x.sub = 0 ∨ Ptr n x.sub
  cut : x.cut < 2^64
  lift : x.lift < 2^64

theorem Key.Valid.mono {x : Key} {n n'} (h : x.Valid n) (le : n ≤ n') : x.Valid n' :=
  ⟨h.node.mono le, h.sub.imp_right (·.mono le), h.cut, h.lift⟩

def readKey (m : Mem) (p : Nat) : Key := ⟨m p, m (p+1), m (p+2), m (p+3)⟩

def lookup (m : Mem) (x : Key) : Option Nat :=
  let p := index x.node
  if m p ≠ x.node then none else
  if m (p+1) ≠ x.sub then none else
  if m (p+2) ≠ x.cut then none else
  if m (p+3) ≠ x.lift then none else
  some (m (p+4))

theorem lookup_eq (m : Mem) (x : Key) :
    lookup m x = if readKey m (index x.node) = x then some (m (index x.node + 4)) else none := by
  simp only [lookup, readKey, Key.ext_iff]
  grind

theorem hit_iff {m x r} : lookup m x = some r ↔
    readKey m (index x.node) = x ∧ m (index x.node + 4) = r := by
  rw [lookup_eq]; split <;> simp [*]

/-- Agreement on the actual five-word footprint suffices, even for a miss. -/
theorem lookup_congr {m m' : Mem} {x : Key}
    (h : ∀ a, index x.node ≤ a → a ≤ index x.node + 4 → m' a = m a) :
    lookup m' x = lookup m x := by
  unfold lookup
  dsimp only
  rw [h _ (by omega) (by omega), h (index x.node+1) (by omega) (by omega),
    h (index x.node+2) (by omega) (by omega), h (index x.node+3) (by omega) (by omega),
    h (index x.node+4) (by omega) (by omega)]

/-- First `i` iterations of `clear_memo`. The cursor after the store advances
by six, not by the width of the tested key. -/
def clear (m : Mem) : Nat → Mem
  | 0 => m
  | i+1 => upd (clear m i) (slot i) 0

def cold (m : Mem) := clear m slots

theorem clear_cursor (i : Nat) :
    slot 0 = 2500100 ∧ slot (i+1) = slot i + 6 ∧ (slot i < 2598404 ↔ i < slots) := by
  unfold slot slots; omega

theorem clear_at (m : Mem) (n a : Nat) :
    clear m n a = if ∃ i, i < n ∧ a = slot i then 0 else m a := by
  induction n with
  | zero => simp [clear]
  | succ n ih =>
    rw [clear, upd, ih]
    by_cases e : a = slot n
    · rw [ite_eq_left e, ite_eq_left (show ∃ i, i < n+1 ∧ a = slot i from ⟨n, Nat.lt_succ_self _, e⟩)]
    · rw [ite_eq_right e]
      have eq : (∃ i, i < n+1 ∧ a = slot i) ↔ ∃ i, i < n ∧ a = slot i := by
        constructor
        · rintro ⟨i, hi, ai⟩
          have ne : i ≠ n := fun en => e (en ▸ ai)
          exact ⟨i, by omega, ai⟩
        · rintro ⟨i, hi, ai⟩; exact ⟨i, by omega, ai⟩
      simp only [eq]

theorem cold_frame {a} (m : Mem) (h : a < 2500100 ∨ 2598404 ≤ a) : cold m a = m a := by
  rw [cold, clear_at, ite_eq_right]
  rintro ⟨i, hi, rfl⟩
  have := slot_range hi
  omega

theorem cold_empty {n} (m : Mem) {x : Key} (hp : Ptr n x.node) : lookup (cold m) x = none := by
  have z : cold m (index x.node) = 0 := by
    rw [cold, clear_at]; exact ite_eq_left hp.aligned
  have := hp.range
  simp [lookup, z, show 0 ≠ x.node by omega]

/-- Common store sequence at `miss` and `remember`. -/
def store5 (m : Mem) (p : Nat) (x : Key) (r : Nat) : Mem :=
  let m := upd m p x.node
  let m := upd m (p+1) x.sub
  let m := upd m (p+2) x.cut
  let m := upd m (p+3) x.lift
  upd m (p+4) r

theorem store5_read (m p x r) :
    readKey (store5 m p x r) p = x ∧ store5 m p x r (p+4) = r := by
  simp [store5, readKey, upd]

theorem store5_frame {p a} (m x r) (away : a < p ∨ p+4 < a) :
    store5 m p x r a = m a := by
  simp only [store5, upd]; grind

def publish (m : Mem) (x : Key) (r : Nat) := store5 m (index x.node) x r

/-- Exact replacement semantics. A collision can only remove a hit, and a
match on just three fields is insufficient, even within the same node. -/
theorem lookup_publish {m x y r n n'} (hx : Ptr n x.node) (hy : Ptr n' y.node) :
    lookup (publish m x r) y =
      if index y.node = index x.node then (if x = y then some r else none) else lookup m y := by
  by_cases eq : index y.node = index x.node
  · obtain ⟨key, value⟩ := store5_read m (index x.node) x r
    rw [ite_eq_left eq, lookup_eq, eq, publish, key, value]
  · rw [ite_eq_right eq]
    have := hy.aligned.apart hx.aligned eq
    exact lookup_congr fun _ lo hi => store5_frame m x r (by omega)

end FormLang.Stage2.TermMemo
