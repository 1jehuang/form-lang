import FormLang.KernelLevel
import Std.Data.HashMap

/-!
# Symbolic level RAM: layout and copy loop

Word offsets, not byte addresses. `Mem` is a sparse executable presentation
of RAM. A missing key reads zero, but `Rep` puts no zero-initialization
requirement on the stack, temporary, cache, unused capacity or other arenas.
The end of the pool is **read from [9915]**, not supplied to the search.
-/
namespace FormLang.KernelLevel.Ram

abbrev Mem := Std.HashMap Nat Nat

def load (m : Mem) (a : Nat) : Nat := m[a]?.getD 0

def store (m : Mem) (a v : Nat) : Mem := m.insert a v

theorem load_store (m : Mem) (a b v : Nat) :
    load (store m a v) b = if b = a then v else load m b := by
  by_cases h : b = a
  · simp [h, load, store]
  · simp [h, Ne.symm h, load, store, Std.HashMap.getElem?_insert]

/-- An arbitrary RV64 word at every RAM address. Only accessed addresses
need to be in bounds, proved separately for each block. -/
def Fits (m : Mem) : Prop := ∀ a, load m a < 2^64

/-- The actual 16 successive groups of one base and four arm words. -/
def Block (m : Mem) (p : Nat) (u : Table) : Prop :=
  ∀ q : Fin 80, load m (p + q.val) = u.word q

/-- Layout only. No syntactic, liveness or uniqueness assumption is needed
for the search or copy. `Valid` is used for the semantic corollaries. -/
structure Rep (m : Mem) (P : Pool) : Prop where
  fits : Fits m
  cap : P.length ≤ 213
  cursor : load m 9915 = address P.length
  entry : ∀ i u, P[i]? = some u → Block m (address i) u

variable {m : Mem} {P : Pool} {p i n a : Nat} {u : Table}

theorem Fits.store_word (wide : Fits m) (a : Nat) {v : Nat} (small : v < 2^64) :
    Fits (store m a v) := by
  intro b
  rw [load_store]
  split
  · exact small
  · exact wide b

theorem init (wide : Fits m) : Rep (store m 9915 16760144) [] := by
  refine ⟨wide.store_word _ (by decide), by simp, ?_, by simp⟩
  rw [load_store, ite_eq_left rfl]
  rfl

theorem address_step (i : Nat) : address i + 80 = address (i+1) := by
  unfold address
  omega

/-- A full pool leaves 32 words unused. In particular even a fully advanced
cursor fits, but cannot be a valid copy destination. -/
theorem Rep.bounds (h : Rep m P) :
    16760144 ≤ load m 9915 ∧ load m 9915 ≤ 16777184 ∧
    (load m 9915 ≤ 16777136 ↔ P.length < 213) := by
  rw [h.cursor, new_guard]
  have := h.cap
  unfold address
  omega

/-- Both operands of `level_copy` are valid, disjoint RAM addresses at
*every* iteration, including the final word of the last allowed table. -/
theorem copy_indices (room : i < 213) (q : Fin 80) :
    16760064 + q.val < address i ∧ address i + q.val < 16777216 ∧
    address i + 80 ≤ 16777184 := by
  unfold address
  omega

/-- Fill in ascending `q` order. `f` sees the actual memory after all earlier
stores, not a snapshot. Used by `level_copy` and temporary construction. -/
def fill (m : Mem) (p : Nat) (f : Mem → Nat → Nat) : Nat → Mem
  | 0 => m
  | n+1 =>
    let r := fill m p f n
    store r (p+n) (f r n)

variable {f : Mem → Nat → Nat}

theorem fill_outside (outside : a < p ∨ p+n ≤ a) :
    load (fill m p f n) a = load m a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fill, load_store, ite_eq_right (by omega)]
    exact ih (by omega)

theorem fill_inside {q : Nat} (inside : q < n) :
    load (fill m p f n) (p+q) = f (fill m p f q) q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fill, load_store]
    by_cases eq : q = n
    · rw [eq, ite_eq_left rfl]
    · rw [ite_eq_right (by omega)]
      exact ih (by omega)

/-- `level_new` after its guard: 80 individual copies, *then* publish
`p+80` in [9915]. No other part of the pool or level stack is cleared. -/
def append (m : Mem) (p : Nat) : Mem :=
  let copied := fill m p (fun r q => load r (16760064+q)) 80
  store copied 9915 (p+80)

theorem append_outside (other : a ≠ 9915) (outside : a < p ∨ p+80 ≤ a) :
    load (append m p) a = load m a := by
  rw [append, load_store, ite_eq_right other, fill_outside outside]

theorem append_inside (base : 16760144 ≤ p) (q : Fin 80) :
    load (append m p) (p+q.val) = load m (16760064+q.val) := by
  rw [append, load_store, ite_eq_right (by omega), fill_inside q.isLt]
  exact fill_outside (.inl (by omega))

theorem Fits.append_word (wide : Fits m) (room : i < 213) : Fits (append m (address i)) := by
  intro a
  by_cases cursor : a = 9915
  · rw [cursor, append, load_store, ite_eq_left rfl]
    unfold address
    omega
  by_cases away : a < address i ∨ address i + 80 ≤ a
  · rw [append_outside cursor away]
    exact wide _
  let q : Fin 80 := ⟨a - address i, by omega⟩
  have eq : a = address i + q.val := by dsimp [q]; omega
  rw [eq, append_inside (by unfold address; omega)]
  exact wide _

theorem Rep.append_table (h : Rep m P) (room : P.length < 213) (tmp : Block m 16760064 u) :
    Rep (append m (address P.length)) (P ++ [u]) := by
  refine ⟨h.fits.append_word room, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_singleton]
    exact room
  · rw [append, load_store, ite_eq_left rfl, List.length_append, List.length_singleton, address_step]
  · intro j v slot q
    by_cases old : j < P.length
    · rw [List.getElem?_append_left old] at slot
      rw [append_outside (by unfold address; omega) (.inl (by unfold address; omega))]
      exact h.entry j v slot q
    · have lt := (List.getElem?_eq_some_iff.mp slot).choose
      simp only [List.length_append, List.length_singleton] at lt
      have eq : j = P.length := by omega
      subst j
      simp only [List.getElem?_concat_length, Option.some.injEq] at slot
      subst v
      rw [append_inside (by unfold address; omega)]
      exact tmp q

end FormLang.KernelLevel.Ram
