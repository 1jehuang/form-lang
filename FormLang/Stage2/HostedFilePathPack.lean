import FormLang.Stage2.HostedFilePathGuard

/-!
# Slot 20: actually packing the full input, basename and parent

Each transfer gets its source and count from the four stores at that site.
Its event contains the resulting memory, including the command word. The
pack proofs below check the words at the instant of issue and separate the
two destinations, even when the input and caller data overlap.
-/
namespace FormLang.Stage2.HostedFile.Path
open HostPort
open Artifact (Bytes)
open HostPath (Parts cells pathname)

/-- Consequences of issuing one of the two pathname pack instructions. -/
structure Packet (t u : St) (es : List Event) (dst src : Nat) (bs : Bytes) : Prop where
  regs : u.regs = t.regs
  records : Records es [.pack dst src (bs.length + 1) 1 (bs ++ [0])]
  stored : bytes u.mem dst (bs.length + 1) = bs ++ [0]
  keeps : ∀ i, (i < 9995 ∨ 9999 < i) → (i < dst ∨ dst + 1000 ≤ i) → Keeps t u es i

private def args (t : St) (dst src n : Nat) : St :=
  store (store (store (store t 9995 dst) 9996 src) 9997 n) 9998 1

private def sent (t : St) (dst src n : Nat) : Event := transfer (args t dst src n) 5

private def out (t : St) (dst src n : Nat) : St :=
  serve (args t dst src n) (sent t dst src n).after

private theorem name_run (t : St) (src len : Nat)
    (ptr : t.regs R.name = src) (stop : t.regs R.p = src + len) (bound : len < 4096) :
    Run B.pack_name t B.name_saved (out t 52000 src (len+1)) [sent t 52000 src (len+1)] := by
  have cnt : t.regs R.p - t.regs R.name + 1 = len + 1 := by omega
  have inc : t.regs R.p - t.regs R.name + 1 < 2^64 := by omega
  rw [← cnt, ← ptr]
  refine .slot (.slot ?_)
  exact .slot (.slot (.pack .refl)) (safe := ⟨⟨trivial, trivial⟩, trivial, inc⟩)

private theorem path_run (t : St) (src len : Nat)
    (ptr : t.regs R.path = src) (stop : t.regs R.p = src + len) (bound : len < 4096) :
    Run B.pack_path t B.dispatch (out t 51000 src (len+1)) [sent t 51000 src (len+1)] := by
  have cnt : t.regs R.p - t.regs R.path + 1 = len + 1 := by omega
  have inc : t.regs R.p - t.regs R.path + 1 < 2^64 := by omega
  rw [← cnt, ← ptr]
  refine .slot (.slot ?_)
  exact .slot (.slot (.pack .refl)) (safe := ⟨⟨trivial, trivial⟩, trivial, inc⟩)

private theorem args_frame (t : St) (dst src n i : Nat) (off : i < 9995 ∨ 9999 < i) :
    (args t dst src n).mem i = t.mem i := by
  have ne : ∀ k, 9995 ≤ k → k < 9999 → i ≠ k := by omega
  simp [args, store, Isa.upd, ne]

private theorem packet (t : St) (dst src : Nat) (bs : Bytes)
    (slot : 51000 ≤ dst ∧ dst ≤ 52000) (range : 60000 ≤ src ∧ src < 10000000)
    (bound : bs.length < 4096)
    (packed : HostPacking.pack 1 (cells t.mem src (bs.length + 1)) = some (bs ++ [0])) :
    Packet t (out t dst src (bs.length + 1)) [sent t dst src (bs.length + 1)] dst src bs := by
  let u := args t dst src (bs.length + 1)
  have slots : Slots u dst src (bs.length + 1) 1 := ⟨rfl, rfl, rfl, rfl⟩
  have same : cells u.mem src (bs.length + 1) = cells t.mem src (bs.length + 1) :=
    cells_eq fun i _ => args_frame _ _ _ _ _ (by omega)
  rw [← same] at packed
  have allowed : Allowed (transfer u 5) := .pack slots (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) packed
  refine ⟨rfl, .single (.pack slots packed allowed), ?_, ?_⟩
  · change bytes (transfer u 5).after dst (bs.length + 1) = _
    rw [slots.pack_after (by omega) packed,
      show bs.length + 1 = (bs ++ [0]).length by rw [List.length_append, List.length_singleton]]
    exact bytes_putBytes _ _ _
  · intro i off away
    have frame : u.mem i = t.mem i := args_frame _ _ _ _ _ off
    have far : i < dst ∨ dst + ((bs ++ [0]).length + 7) / 8 ≤ i := by
      rw [List.length_append, List.length_singleton]; omega
    refine ⟨(slots.pack_frame (by omega) packed (by omega) far).trans frame, ?_⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    change Isa.upd u.mem 9999 5 i = _
    rw [Isa.upd, ite_eq_right (by omega), frame]

variable {s t u : St} {es : List Event} {a : Parts}

/-- On input, `path` is still the original pointer, including for `.` and
`..`. It is not redirected to the copy of the path. -/
theorem Split.input (h : Split s t a)
    (good : pathname s.mem (s.regs R.path) (s.regs R.mode) = some a) :
    ∃ u es, Run B.pack_path t B.dispatch u es ∧ Packet t u es 51000 (s.regs R.path) a.raw := by
  have ok := HostPath.pathname_exact.mp good
  obtain ⟨low, bound, high⟩ := ok.window
  have same : cells t.mem (s.regs R.path) (a.raw.length + 1) =
      cells s.mem (s.regs R.path) (a.raw.length + 1) :=
    cells_eq fun i _ => h.frame _ (by omega) (by omega)
  refine ⟨_, _, path_run t _ _ h.path h.p bound, packet _ _ _ _ (by decide) (by omega) bound ?_⟩
  rw [same, (HostPath.through_exact.mp ok.words).2, HostPath.pack_codes]

theorem Split.basename (h : Split s t a)
    (good : pathname s.mem (s.regs R.path) (s.regs R.mode) = some a) :
    ∃ u es, Run B.pack_name t B.name_saved u es ∧
      Packet t u es 52000 (s.regs R.path + a.dir.length) a.name := by
  have ok := HostPath.pathname_exact.mp good
  have range := h.name_bounds ok.window
  have words := h.suffix ok.words ok.window
  rw [h.name] at range words
  have stop : t.regs R.p = s.regs R.path + a.dir.length + a.name.length := by
    rw [h.p, Parts.raw, List.length_append, Nat.add_assoc]
  have bound := Nat.lt_of_le_of_lt ok.legal.2.1 (show 255 < 4096 by decide)
  refine ⟨_, _, name_run t _ _ h.name stop bound, packet _ _ _ _ (by decide) (by omega) bound ?_⟩
  rw [(HostPath.through_exact.mp words).2, HostPath.pack_codes]

/-! ## Rewriting the scratch copy into a NUL-terminated parent -/

/-- The two source assignments leave the original basename register live. -/
structure Prepared (u v : St) : Prop where
  regs : ∀ r, r ≠ R.p → r ≠ R.path → v.regs r = u.regs r
  frame : ∀ i, (i < 60000 ∨ 64096 ≤ i) → v.mem i = u.mem i

private def parent (u : St) (a : Parts) : St :=
  let p := setReg u R.p (60000 + a.dir.length)
  let q := if a.dir = [] then setReg (store p 60000 46) R.p 60001 else p
  setReg (store q (60000 + a.parent.length) 0) R.path 60000

private theorem at_parent (u : St) (p : Nat) (ptr : u.regs R.p = p)
    (low : 60000 ≤ p) (high : p < 64096) :
    Run B.parent_path u B.pack_path (setReg (store u p 0) R.path 60000) [] := by
  have off : u.regs R.p ≠ 9999 := by omega
  have addr : u.regs R.p < 33554432 := by omega
  rw [← ptr]
  exact .store' off ⟨trivial, trivial, addr⟩ (.assign (.label .refl))

private theorem parent_run (u : St) (a : Parts) (ptr : u.regs R.name = u.regs R.path + a.dir.length)
    (high : u.regs R.name < 10000000) (bound : a.parent.length < 4096) :
    Run B.name_saved u B.pack_path (parent u a) [] := by
  have safe : 60000 + u.regs R.name < 2^64 := by omega
  have addr : 60000 + u.regs R.name - u.regs R.path = 60000 + a.dir.length := by omega
  refine .assign' ⟨⟨trivial, trivial, safe⟩, trivial⟩ ?_
  change Run _ (setReg u R.p (60000 + u.regs R.name - u.regs R.path)) _ _ _
  rw [addr]
  by_cases empty : a.dir = []
  · simp only [parent, Parts.parent, empty, ↓reduceIte, List.length_nil, Nat.add_zero,
      List.length_singleton]
    refine .no (decide_eq_false (fun ne : (60000 : Nat) ≠ 60000 => ne rfl)) ?_
    refine .store' (show (60000 : Nat) ≠ 9999 by decide)
      ⟨trivial, trivial, show 60000 < 33554432 by decide⟩ ?_
    exact .assign' ⟨trivial, trivial, show 60000 + 1 < 2^64 by decide⟩
      (.label (at_parent _ 60001 rfl (by decide) (by decide)))
  have ne : 60000 + a.dir.length ≠ 60000 := by simp [empty]
  simp only [parent, Parts.parent, ite_eq_right empty] at bound ⊢
  exact .yes (decide_eq_true ne) (at_parent _ _ rfl (by omega) (by omega))

private theorem prepared (u : St) (a : Parts) (bound : a.parent.length < 4096) :
    Prepared u (parent u a) := by
  constructor
  · intro r p path
    unfold parent; split <;> simp [setReg, store, p, path]
  · intro i off
    have last : i ≠ 60000 + a.parent.length := by omega
    have start : i ≠ 60000 := by omega
    unfold parent; split <;> simp [setReg, store, Isa.upd, last, start]

private theorem parent_stop (u : St) (a : Parts) :
    (parent u a).regs R.p = 60000 + a.parent.length := by
  simp only [parent, Parts.parent]
  split <;> rfl

private theorem terminated (m : Mem) (p n : Nat) :
    cells (Isa.upd m (p+n) 0) p (n+1) = cells m p n ++ [0] := by
  have last (m : Mem) : cells m p (n+1) = cells m p n ++ [m (p+n)] := by
    simp [cells, List.range_succ]
  rw [last, cells_upd (.inr (Nat.le_refl _)), Isa.upd, ite_eq_left rfl]

private theorem Split.parent_cells (h : Split s t a)
    (name : Packet t u es 52000 (s.regs R.path + a.dir.length) a.name)
    (write : ¬ s.regs R.mode ≤ 2) :
    cells (parent u a).mem 60000 (a.parent.length + 1) =
      HostPath.pathWords s.mem (s.regs R.path) (s.regs R.mode) a := by
  have offset : 60000 + (s.regs R.path + a.dir.length) - s.regs R.path = 60000 + a.dir.length :=
    by omega
  simp only [HostPath.pathWords, ite_eq_right write, offset, Nat.add_eq_left,
    List.length_eq_zero_iff, Nat.add_sub_cancel_left]
  by_cases empty : a.dir = []
  · simp only [parent, Parts.parent, empty, ↓reduceIte]; rfl
  simp only [parent, Parts.parent, ite_eq_right empty]
  change cells (Isa.upd u.mem (60000 + a.dir.length) 0) 60000 (a.dir.length + 1) = _
  rw [terminated]
  congr 1
  apply List.map_congr_left
  intro i hi
  have len := List.mem_range.mp hi
  have copied := h.copied i (by rw [Parts.raw, List.length_append]; omega)
  exact (name.keeps _ (by omega) (by omega)).frame.trans copied

/-- Publication packs the basename before terminating the copy at the
last slash. For a slashless path the two scratch words become `.` and NUL. -/
theorem Split.directory (h : Split s t a)
    (good : pathname s.mem (s.regs R.path) (s.regs R.mode) = some a)
    (write : ¬ s.regs R.mode ≤ 2)
    (name : Packet t u es 52000 (s.regs R.path + a.dir.length) a.name) :
    ∃ v w fs, Run B.name_saved u B.dispatch w fs ∧ Prepared u v ∧ Packet v w fs 51000 60000 a.parent := by
  have ok := HostPath.pathname_exact.mp good
  have high := (h.name_bounds ok.window).2
  have bound : a.parent.length < 4096 := ok.packed_bounds.2.2.2.2.1
  have run := parent_run u a (by rw [name.regs, h.name, h.path]) (by rwa [name.regs]) bound
  have path := path_run (parent u a) 60000 _ rfl (parent_stop u a) bound
  refine ⟨_, _, _, run.trans path, prepared u a bound, packet _ _ _ _ (by decide) (by decide) bound ?_⟩
  rw [h.parent_cells name write, (HostPath.pack_path good).1, ite_eq_right write]

end FormLang.Stage2.HostedFile.Path
