import FormLang.Stage2.HostedFilePhases

/-!
# Slot 20: execute the bounded pathname scan

At `scan`, the bytes already inspected form an exact last-slash split. The
original words are still available and the same prefix has been copied to
60000. An early exit need not have seen a terminator. Neither the load nor
the addition `path + 4096` needs to be safe past the address guard.
-/
namespace FormLang.Stage2.HostedFile.Path
open HostPort
open HostPath (Parts Through Window pathname)
open Artifact (Bytes)

/-- Unchanged caller data and the path diagnostic until the first pack. -/
structure Mark (s t : St) : Prop where
  mode : t.regs R.mode = s.regs R.mode
  size : t.regs R.size = s.regs R.size
  width : t.regs R.width = s.regs R.width
  data : t.regs R.data = s.regs R.data
  path : t.regs R.path = s.regs R.path
  diag : t.mem 50007 = 2
  frame : ∀ i, i ≠ 50007 → (i < 60000 ∨ 64096 ≤ i) → t.mem i = s.mem i

/-- At the first zero, `name` points immediately after the last slash.
The NUL is not part of the copy. -/
structure Split (s t : St) (a : Parts) : Prop extends Mark s t where
  name : t.regs R.name = s.regs R.path + a.dir.length
  p : t.regs R.p = s.regs R.path + a.raw.length
  copied : ∀ i < a.raw.length, t.mem (60000 + i) = s.mem (s.regs R.path + i)
  separated : a.Separated

inductive Scanned (s : St) : Cursor → St → Prop where
  | halt {t : St} (mark : Mark s t)
      (bad : pathname s.mem (s.regs R.path) (s.regs R.mode) = none) : Scanned s B.halt t
  | found {t : St} {a : Parts} (cut : Split s t a) (words : Through s.mem (s.regs R.path) a.raw)
      (window : Window (s.regs R.path) a.raw) : Scanned s B.path_end t

private def diagnostic (s : St) : St := store s 50007 2

private def initial (s : St) : St :=
  setReg (setReg (diagnostic s) R.name (s.regs R.path)) R.p (s.regs R.path)

private def loaded (t : St) (c : Nat) : St := setReg t R.ch c

private def copied (t : St) (c : Nat) : St :=
  store (loaded t c) (60000 + t.regs R.p - t.regs R.path) c

private def next (t : St) (c : Nat) : St :=
  let u := copied t c
  setReg (if c = 47 then setReg u R.name (t.regs R.p + 1) else u) R.p (t.regs R.p + 1)

private def extend (a : Parts) (b : UInt8) : Parts :=
  if b = 47 then ⟨a.raw ++ [b], []⟩ else ⟨a.dir, a.name ++ [b]⟩

private theorem extend_raw (a : Parts) (b : UInt8) : (extend a b).raw = a.raw ++ [b] := by
  unfold extend
  split <;> simp [Parts.raw]

private theorem extend_separated {a : Parts} (sep : a.Separated) (b : UInt8) :
    (extend a b).Separated := by
  unfold extend
  split
  · subst b; exact ⟨.inr ⟨a.raw, rfl⟩, by simp⟩
  · rename_i ne; exact ⟨sep.1, by simp [sep.2, Ne.symm ne]⟩

/-! ## The individual source edges -/

private theorem start (s : St) (low : 100000 ≤ s.regs R.path) :
    Run B.pathname s B.scan (initial s) [] :=
  .slot (.no (decide_eq_false (Nat.not_lt.mpr low)) (.assign (.assign (.label .refl))))

private theorem stop (t : St) (prev : t.regs R.path ≤ t.regs R.p)
    (limit : t.regs R.p ≥ 10000000 ∨ t.regs R.p ≥ t.regs R.path + 4096) :
    Run B.scan t B.halt t [] := by
  by_cases high : t.regs R.p ≥ 10000000
  · exact .yes (decide_eq_true high) .refl
  have safe : t.regs R.path + 4096 < 2^64 := by omega
  exact .no (decide_eq_false high) (.yes' (decide_eq_true (limit.resolve_left high))
    ⟨trivial, trivial, trivial, safe⟩ .refl)

private def tested (c : Nat) : Cursor :=
  if c > 255 then B.halt else if c = 0 then B.path_end else B.copy_cell

private theorem probe (t : St) (prev : t.regs R.path ≤ t.regs R.p)
    (high : t.regs R.p < 10000000) (len : t.regs R.p < t.regs R.path + 4096) :
    Run B.scan t (tested (t.mem (t.regs R.p))) (loaded t (t.mem (t.regs R.p))) [] := by
  have safe : t.regs R.path + 4096 < 2^64 := by omega
  have addr : t.regs R.p < 33554432 := by omega
  refine .no (decide_eq_false (Nat.not_le.mpr high)) ?_
  refine .no' (decide_eq_false (Nat.not_le.mpr len)) ⟨trivial, trivial, trivial, safe⟩ ?_
  refine .assign' ⟨trivial, addr⟩ ?_
  unfold tested
  split
  · rename_i wide; exact .yes (decide_eq_true wide) .refl
  · rename_i small
    refine .no (decide_eq_false small) ?_
    split
    · rename_i z; exact .yes (decide_eq_true z) .refl
    · rename_i nz; exact .no (decide_eq_false nz) .refl

private theorem copy_run (t : St) (c : Nat) (prev : t.regs R.path ≤ t.regs R.p)
    (high : t.regs R.p < 10000000) :
    Run B.copy_cell (loaded t c) B.scan (next t c) [] := by
  have off : 60000 + t.regs R.p - t.regs R.path ≠ 9999 := by omega
  have addr : 60000 + t.regs R.p - t.regs R.path < 33554432 := by omega
  have safe : 60000 + t.regs R.p < 2^64 := by omega
  have inc : t.regs R.p + 1 < 2^64 := by omega
  refine .store' off ⟨⟨⟨trivial, trivial, safe⟩, trivial⟩, trivial, addr⟩ ?_
  by_cases slash : c = 47
  · rw [next, ite_eq_left slash]
    refine .no (decide_eq_false (fun ne : c ≠ 47 => ne slash)) ?_
    exact .assign' ⟨trivial, trivial, inc⟩ (.label (.assign' ⟨trivial, trivial, inc⟩ (.jump .refl)))
  · rw [next, ite_eq_right slash]
    exact .yes (decide_eq_true slash) (.assign' ⟨trivial, trivial, inc⟩ (.jump .refl))

/-! ## Loop invariant -/

private structure Inv (s t : St) (a : Parts) : Prop extends Split s t a where
  low : 100000 ≤ s.regs R.path
  nonzero : ∀ i < a.raw.length, s.mem (s.regs R.path + i) ≠ 0
  through : ∀ bs, Through s.mem (t.regs R.p) bs → Through s.mem (s.regs R.path) (a.raw ++ bs)

private theorem mark_diag (s : St) : Mark s (diagnostic s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ ne _ => ite_eq_right ne⟩

private theorem initial_inv (s : St) (low : 100000 ≤ s.regs R.path) :
    Inv s (initial s) ⟨[], []⟩ := by
  have mark : Mark s (initial s) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, (mark_diag s).frame⟩
  exact ⟨⟨mark, rfl, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h),
    ⟨.inl rfl, by simp⟩⟩, low, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => h⟩

variable {s t : St} {a : Parts}

private theorem Mark.loaded (h : Mark s t) (c : Nat) : Mark s (loaded t c) :=
  ⟨h.mode, h.size, h.width, h.data, h.path, h.diag, h.frame⟩

private theorem Split.loaded (h : Split s t a) (c : Nat) : Split s (loaded t c) a :=
  ⟨h.toMark.loaded c, h.name, h.p, h.copied, h.separated⟩

private theorem Split.prev (h : Split s t a) : t.regs R.path ≤ t.regs R.p := by
  rw [h.path, h.p]; omega

private theorem Inv.cell (h : Inv s t a) : t.mem (t.regs R.p) = s.mem (t.regs R.p) := by
  have low := h.low
  have ptr := h.p
  exact h.frame _ (by omega) (by omega)

private theorem Split.next_mem (h : Split s t a) (c : Nat) :
    (next t c).mem = Isa.upd t.mem (60000 + a.raw.length) c := by
  have addr : 60000 + t.regs R.p - t.regs R.path = 60000 + a.raw.length := by
    rw [h.path, h.p]; omega
  rw [← addr, next]
  split <;> rfl

private theorem Split.next_mark (h : Split s t a) (c : Nat) (len : a.raw.length < 4096) :
    Mark s (next t c) := by
  have frame (i) (off : i < 60000 ∨ 64096 ≤ i) : (next t c).mem i = t.mem i := by
    rw [h.next_mem, Isa.upd, ite_eq_right (by omega)]
  have reg (r : Fin 21) (pn : r ≠ R.p) (name : r ≠ R.name) (ch : r ≠ R.ch) :
      (next t c).regs r = t.regs r := by
    unfold next; split <;> simp [Path.copied, Path.loaded, store, setReg, pn, name, ch]
  exact ⟨(reg _ (by decide) (by decide) (by decide)).trans h.mode,
    (reg _ (by decide) (by decide) (by decide)).trans h.size,
    (reg _ (by decide) (by decide) (by decide)).trans h.width,
    (reg _ (by decide) (by decide) (by decide)).trans h.data,
    (reg _ (by decide) (by decide) (by decide)).trans h.path,
    (frame _ (by decide)).trans h.diag, fun i ne off => (frame i off).trans (h.frame i ne off)⟩

private theorem next_p (t : St) (c : Nat) : (next t c).regs R.p = t.regs R.p + 1 := rfl

private theorem Split.next_name (h : Split s t a) (b : UInt8) :
    (next t b.toNat).regs R.name = s.regs R.path + (extend a b).dir.length := by
  have slash : b.toNat = 47 ↔ b = 47 := UInt8.toNat_inj (b := 47)
  by_cases hit : b = 47
  · simp only [next, extend, hit, ↓reduceIte, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add]
    change t.regs R.p + 1 = _
    rw [h.p, Nat.add_assoc]
  · rw [next, ite_eq_right (mt slash.mp hit), extend, ite_eq_right hit]
    exact h.name

private theorem Split.next_copy (h : Split s t a) (b : UInt8)
    (value : s.mem (t.regs R.p) = b.toNat) :
    ∀ i < (extend a b).raw.length,
      (next t b.toNat).mem (60000 + i) = s.mem (s.regs R.path + i) := by
  rw [extend_raw, List.length_append, List.length_singleton, h.next_mem]
  intro i lt
  by_cases eq : i = a.raw.length
  · subst i
    rw [Isa.upd, ite_eq_left rfl, ← h.p, value]
  rw [Isa.upd, ite_eq_right (by omega), h.copied i (by omega)]

private theorem Inv.step (h : Inv s t a) (len : a.raw.length < 4096)
    (b : UInt8) (value : s.mem (t.regs R.p) = b.toNat) (nz : b ≠ 0) :
    Inv s (next t b.toNat) (extend a b) := by
  refine ⟨⟨h.toSplit.next_mark _ len, h.toSplit.next_name _, ?_, h.toSplit.next_copy b value,
    extend_separated h.separated b⟩, h.low, ?_, ?_⟩
  · rw [next_p, h.p, extend_raw, List.length_append, List.length_singleton, Nat.add_assoc]
  · rw [extend_raw, List.length_append, List.length_singleton]
    intro i lt
    by_cases eq : i = a.raw.length
    · rw [eq, ← h.p, value]; exact fun z => nz (UInt8.toNat_inj.mp z)
    exact h.nonzero _ (by omega)
  · intro bs tail
    rw [next_p] at tail
    rw [extend_raw, List.append_assoc]
    apply h.through
    exact ⟨value, nz, tail⟩

private theorem Inv.missing (h : Inv s t a)
    (limit : t.regs R.p ≥ 10000000 ∨ t.regs R.p ≥ t.regs R.path + 4096) :
    pathname s.mem (s.regs R.path) (s.regs R.mode) = none := by
  rw [h.p, h.path] at limit
  exact HostPath.reject_unterminated fun i len high => h.nonzero i (by omega)

private theorem scan_loop {t : St} {a : Parts} (h : Inv s t a) :
    ∃ q u, Run B.scan t q u [] ∧ Scanned s q u := by
  have prev := h.toSplit.prev
  by_cases limit : t.regs R.p ≥ 10000000 ∨ t.regs R.p ≥ t.regs R.path + 4096
  · exact ⟨_, _, stop t prev limit, .halt h.toMark (h.missing limit)⟩
  have high : t.regs R.p < 10000000 := by omega
  have len : t.regs R.p < t.regs R.path + 4096 := by omega
  have checked := probe t prev high len
  rw [h.cell, tested] at checked
  by_cases wide : s.mem (t.regs R.p) > 255
  · rw [ite_eq_left wide] at checked
    rw [h.p] at wide
    exact ⟨_, _, checked, .halt (h.toMark.loaded _) (HostPath.reject_wide h.nonzero wide)⟩
  have room : a.raw.length < 4096 := by rw [h.p, h.path] at len; omega
  rw [ite_eq_right wide] at checked
  by_cases zero : s.mem (t.regs R.p) = 0
  · rw [ite_eq_left zero] at checked
    have words := h.through [] zero
    rw [List.append_nil] at words
    exact ⟨_, _, checked, .found (h.toSplit.loaded _) words ⟨h.low, room, h.p ▸ high⟩⟩
  rw [ite_eq_right zero] at checked
  let b := (s.mem (t.regs R.p)).toUInt8
  have exactByte : b.toNat = s.mem (t.regs R.p) :=
    UInt8.toNat_ofNat_of_lt' (by change s.mem (t.regs R.p) < 256; omega)
  have nz : b ≠ 0 := fun z => zero (exactByte.symm.trans (congrArg UInt8.toNat z))
  rw [← exactByte] at checked
  obtain ⟨q, u, rest, result⟩ := scan_loop (h.step room b exactByte.symm nz)
  exact ⟨q, u, checked.thenSilent ((copy_run t _ prev high).thenSilent rest), result⟩
termination_by 4096 - a.raw.length
decreasing_by rw [extend_raw, List.length_append, List.length_singleton]; omega

/-- Lines 36..53 for any address, including one outside the word region.
The only remaining tests are on the basename and mode. -/
theorem scan (s : St) : ∃ q t, Run B.pathname s q t [] ∧ Scanned s q t := by
  by_cases bad : s.regs R.path < 100000
  · refine ⟨B.halt, diagnostic s, .slot (.yes (decide_eq_true bad) .refl), .halt (mark_diag s) ?_⟩
    rw [pathname, ite_eq_left bad]
  have low := Nat.le_of_not_lt bad
  obtain ⟨q, t, rest, result⟩ := scan_loop (initial_inv s low)
  exact ⟨q, t, (start s low).thenSilent rest, result⟩

end FormLang.Stage2.HostedFile.Path
