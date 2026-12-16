import FormLang.Stage2.HostPacking

/-! The `pathname` through `pack_path` algorithms of `bootstrap/files.form`.
The memory argument is a stable snapshot of unsigned host words. A path is
one byte per word, not a string. A `Parts` accumulator represents the copy
at 60000 split at the current `name` register. The 4096 units of fuel count
*all* allowed probes, including the NUL. This is an algorithmic model, not
a proof of the interpreter or the implementation of the transfer commands. -/
namespace FormLang.Stage2.HostPath
open Artifact (Bytes codes)

abbrev Memory := Nat → Nat

/-- Consecutive words from a raw ABI pointer. -/
def cells (m : Memory) (p n : Nat) : List Nat := (List.range n).map (fun i => m (p + i))

private theorem cells_succ (m : Memory) (p n : Nat) :
    cells m p (n + 1) = m p :: cells m (p + 1) n := by
  simp only [cells, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_right_comm p 1, Nat.add_assoc]

/-- Each byte has its *exact* unsigned value in memory, up to the first
zero word. No restriction is imposed on any later word. -/
def Through (m : Memory) : Nat → Bytes → Prop
  | p, [] => m p = 0
  | p, b :: bs => m p = b.toNat ∧ b ≠ 0 ∧ Through m (p + 1) bs

theorem through_exact {m p bs} :
    Through m p bs ↔ 0 ∉ bs ∧ cells m p (bs.length + 1) = codes (bs ++ [0]) := by
  induction bs generalizing p with
  | nil => simp [Through, cells, codes]
  | cons b bs ih =>
    rw [Through, ih, cells_succ m p]
    simp only [codes, List.mem_cons, List.cons_append, List.map_cons, List.cons.injEq, not_or]
    exact ⟨fun ⟨head, nz, tail, rest⟩ => ⟨⟨Ne.symm nz, tail⟩, head, rest⟩,
      fun ⟨⟨nz, tail⟩, head, rest⟩ => ⟨head, Ne.symm nz, tail, rest⟩⟩

theorem Through.unique {m p a b} (ha : Through m p a) (hb : Through m p b) : a = b := by
  induction a generalizing p b with
  | nil =>
    cases b with
    | nil => rfl
    | cons c cs =>
      rw [Through] at ha
      rw [Through] at hb
      exact False.elim (hb.2.1 (UInt8.toNat_inj.mp (hb.1.symm.trans ha)))
  | cons c cs ih =>
    rw [Through] at ha
    cases b with
    | nil =>
      rw [Through] at hb
      exact False.elim (ha.2.1 (UInt8.toNat_inj.mp (ha.1.symm.trans hb)))
    | cons d ds =>
      rw [Through] at hb
      rw [UInt8.toNat_inj.mp (ha.1.symm.trans hb.1), ih ha.2.2 hb.2.2]

theorem Through.suffix {m p front back} (h : Through m p (front ++ back)) :
    Through m (p + front.length) back := by
  induction front generalizing p with
  | nil => exact h
  | cons b bs ih =>
    rw [List.cons_append, Through] at h
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih h.2.2

structure Parts where
  dir : Bytes
  name : Bytes
  deriving DecidableEq

def Parts.raw (s : Parts) := s.dir ++ s.name

def Parts.parent (s : Parts) : Bytes := if s.dir = [] then [46] else s.dir

/-- The last slash belongs to the directory. In particular `/out` has
parent `/`, and neither repeated slashes nor arbitrary byte values are lost. -/
def Parts.Separated (s : Parts) : Prop :=
  (s.dir = [] ∨ ∃ front, s.dir = front ++ [47]) ∧ 47 ∉ s.name

private def advance (s : Parts) (b : UInt8) : Parts :=
  if b = 47 then ⟨s.raw ++ [b], []⟩ else ⟨s.dir, s.name ++ [b]⟩

private theorem advance_raw (s : Parts) (b : UInt8) : (advance s b).raw = s.raw ++ [b] := by
  unfold advance
  split <;> simp [Parts.raw]

private theorem advance_separated {s : Parts} (h : s.Separated) (b : UInt8) :
    (advance s b).Separated := by
  unfold advance
  split
  · subst b; exact ⟨.inr ⟨s.raw, rfl⟩, by simp⟩
  · rename_i ne
    exact ⟨h.1, by simp [h.2, Ne.symm ne]⟩

private theorem fold_raw (s : Parts) (bs : Bytes) :
    (bs.foldl advance s).raw = s.raw ++ bs := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih => rw [List.foldl_cons, ih, advance_raw, List.append_assoc]; rfl

private theorem fold_separated {s : Parts} (h : s.Separated) (bs : Bytes) :
    (bs.foldl advance s).Separated := by
  induction bs generalizing s with
  | nil => exact h
  | cons b bs ih => exact ih (advance_separated h b)

private theorem fold_no_slash (s : Parts) {bs : Bytes} (h : 47 ∉ bs) :
    bs.foldl advance s = ⟨s.dir, s.name ++ bs⟩ := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2, advance, ite_eq_right (Ne.symm h.1)]
    simp

private theorem split_exact (bs : Bytes) (s : Parts) :
    bs.foldl advance ⟨[], []⟩ = s ↔ s.raw = bs ∧ s.Separated := by
  constructor
  · rintro rfl
    exact ⟨fold_raw _ _, fold_separated ⟨.inl rfl, by simp⟩ bs⟩
  · rintro ⟨rfl, dir, name⟩
    have throughDir : s.dir.foldl advance ⟨[], []⟩ = ⟨s.dir, []⟩ := by
      rcases dir with empty | ⟨front, slash⟩
      · rw [empty]; rfl
      · rw [slash, List.foldl_append, List.foldl_cons, List.foldl_nil, advance,
          ite_eq_left rfl, fold_raw]; rfl
    rw [Parts.raw, List.foldl_append, throughDir, fold_no_slash _ name]; rfl

/-- The same last-slash decomposition for a stable directory snapshot.
This does not validate the length or permit a file operation. -/
def parts (bs : Bytes) : Parts := bs.foldl advance ⟨[], []⟩

theorem parts_exact {bs : Bytes} {s : Parts} : parts bs = s ↔ s.raw = bs ∧ s.Separated :=
  split_exact bs s

/-- The address comparison precedes the load. Fuel runs out exactly when
`p = path + 4096`. The accumulator changes only for a non-NUL byte. -/
private def scan (m : Memory) : Nat → Nat → Parts → Option Parts
  | 0, _, _ => none
  | fuel + 1, p, s =>
    if p ≥ 10000000 then none else
    let ch := m p
    if ch > 255 then none else
    if ch = 0 then some s else scan m fuel (p + 1) (advance s ch.toUInt8)

private theorem scan_sound {m n p s t} (ok : scan m n p s = some t) :
    ∃ bs, Through m p bs ∧ bs.length < n ∧ p + bs.length < 10000000 ∧
      bs.foldl advance s = t := by
  induction n generalizing p s with
  | zero => simp [scan] at ok
  | succ n ih =>
    rw [scan] at ok
    split at ok <;> try contradiction
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok
    · rename_i z
      exact ⟨[], z, Nat.zero_lt_succ _, by simp; omega, Option.some.inj ok⟩
    · obtain ⟨bs, rest, len, addr, out⟩ := ih ok
      have ch : (m p).toUInt8.toNat = m p := UInt8.toNat_ofNat_of_lt' (by change m p < 256; omega)
      refine ⟨(m p).toUInt8 :: bs, ?_, Nat.succ_lt_succ len, by rw [List.length_cons]; omega, out⟩
      rw [Through]
      exact ⟨ch.symm, fun h => by rw [h] at ch; simp at ch; omega, rest⟩

private theorem scan_complete {m p bs n} (s : Parts) (words : Through m p bs)
    (len : bs.length < n) (addr : p + bs.length < 10000000) :
    scan m n p s = some (bs.foldl advance s) := by
  induction bs generalizing p n s with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Through] at words
      simp only [List.length_nil, Nat.add_zero] at addr
      simp [scan, Nat.not_le.mpr addr, words]
  | cons b bs ih =>
    rw [Through] at words
    rw [List.length_cons] at len addr
    cases n with
    | zero => contradiction
    | succ n =>
      have nonzero : b.toNat ≠ 0 := fun h => words.2.1 (UInt8.toNat_inj.mp h)
      have small : ¬b.toNat > 255 := Nat.not_lt.mpr (Nat.le_of_lt_succ b.toNat_lt)
      rw [scan, ite_eq_right (by omega), words.1]
      simp only [small, nonzero, ↓reduceIte, Nat.toUInt8, UInt8.ofNat_toNat, List.foldl_cons]
      exact ih _ words.2.2 (by omega) (by omega)

/-- `path_end` rereads the original basename, not a truncated copy. -/
private def notDots (m : Memory) (name p : Nat) : Bool :=
  m name != 46 || (p != name + 1 && (p != name + 2 || m (name + 1) != 46))

private theorem notDots_exact {m name bs} (words : Through m name bs) :
    notDots m name (name + bs.length) = true ↔ bs ≠ [46] ∧ bs ≠ [46, 46] := by
  have dot (b : UInt8) : b.toNat = 46 ↔ b = 46 := UInt8.toNat_inj (b := 46)
  cases bs with
  | nil => rw [Through] at words; simp [notDots, words]
  | cons a rest =>
    rw [Through] at words
    cases rest with
    | nil => simp [notDots, words.1, bne_iff_ne, dot]
    | cons b bs =>
      obtain ⟨first, _, second⟩ := words
      rw [Through] at second
      cases bs <;> simp [notDots, first, second.1, bne_iff_ne, dot]
      by_cases h : a = 46 <;> simp [h]

private def accept (m : Memory) (mode name p : Nat) : Bool :=
  p != name && decide (p ≤ name + 255) && (decide (mode ≤ 2) || notDots m name p)

abbrev Legal (mode : Nat) (name : Bytes) : Prop :=
  name ≠ [] ∧ name.length ≤ 255 ∧ (mode ≤ 2 ∨ (name ≠ [46] ∧ name ≠ [46, 46]))

private theorem accept_exact {m path s} (mode : Nat) (words : Through m path (Parts.raw s)) :
    accept m mode (path + s.dir.length) (path + s.raw.length) = true ↔ Legal mode s.name := by
  have base : Through m (path + s.dir.length) s.name := Through.suffix words
  rw [Parts.raw, List.length_append, ← Nat.add_assoc]
  simp [accept, bne_iff_ne, notDots_exact base, Legal, and_assoc]

/-- Both limits apply to the address of the terminator, not just the last
nonzero byte. -/
abbrev Window (path : Nat) (bs : Bytes) : Prop :=
  100000 ≤ path ∧ bs.length < 4096 ∧ path + bs.length < 10000000

structure Valid (m : Memory) (path mode : Nat) (s : Parts) : Prop where
  words : Through m path s.raw
  window : Window path s.raw
  separated : s.Separated
  legal : Legal mode s.name

/-- Entered after request validation. Modes 1 and 2 read the original
path. Higher modes must also pass the two dot-entry guards. -/
def pathname (m : Memory) (path mode : Nat) : Option Parts :=
  if path < 100000 then none else do
    let s ← scan m 4096 path ⟨[], []⟩
    if accept m mode (path + s.dir.length) (path + s.raw.length) then some s else none

theorem pathname_exact {m path mode s} : pathname m path mode = some s ↔ Valid m path mode s := by
  unfold pathname
  split
  · rename_i low
    exact iff_of_false (by simp) (fun ok => Nat.not_le.mpr low ok.window.1)
  · rename_i low
    rw [Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨t, scanned, accepted⟩
      split at accepted <;> try contradiction
      cases accepted
      rename_i pass
      obtain ⟨bs, words, len, addr, split⟩ := scan_sound scanned
      obtain ⟨rfl, sep⟩ := (split_exact _ _).mp split
      exact ⟨words, ⟨Nat.le_of_not_lt low, len, addr⟩, sep, (accept_exact mode words).mp pass⟩
    · intro ok
      refine ⟨s, ?_, ite_eq_left ((accept_exact mode ok.words).mpr ok.legal)⟩
      rw [scan_complete _ ok.words ok.window.2.1 ok.window.2.2,
        (split_exact s.raw s).mpr ⟨rfl, ok.separated⟩]

/-- Given an exact split of the bytes through NUL, failure of *any* guard
rejects the request. No other split can be silently substituted. -/
theorem pathname_known {m path s} (mode : Nat) (words : Through m path (Parts.raw s))
    (sep : s.Separated) : pathname m path mode =
      if Window path s.raw ∧ Legal mode s.name then some s else none := by
  split
  · rename_i pass
    exact pathname_exact.mpr ⟨words, pass.1, sep, pass.2⟩
  · rename_i fail
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro t ok
    have valid := pathname_exact.mp ok
    have same : t = s := by
      have raw := valid.words.unique words
      exact ((split_exact _ _).mpr ⟨raw, valid.separated⟩).symm.trans
        ((split_exact _ _).mpr ⟨rfl, sep⟩)
    subst t
    exact fail ⟨valid.window, valid.legal⟩

/-- Both a zero-length input and a slash in the last position put `name`
at the terminator. This rejects `/` too, in all modes. -/
theorem reject_empty_name {m path mode dir} (words : Through m path dir)
    (empty : dir = [] ∨ ∃ front, dir = front ++ [47]) : pathname m path mode = none := by
  have raw : Through m path (Parts.raw ⟨dir, []⟩) := by simpa [Parts.raw] using words
  rw [pathname_known mode raw ⟨empty, by simp⟩, ite_eq_right (fun h => h.2.1 rfl)]

theorem dot_entries {m path s} (mode : Nat) (words : Through m path (Parts.raw s))
    (sep : s.Separated) (dot : s.name = [46] ∨ s.name = [46, 46]) :
    pathname m path mode = if Window path s.raw ∧ mode ≤ 2 then some s else none := by
  rw [pathname_known mode words sep]
  rcases dot with one | two <;> simp [Legal, *]

theorem reject_unterminated {m path mode} (missing : ∀ i, i < 4096 → path + i < 10000000 →
    m (path + i) ≠ 0) : pathname m path mode = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro s ok
  have h := pathname_exact.mp ok
  apply missing _ h.window.2.1 h.window.2.2
  have tail := Through.suffix (front := s.raw) (back := []) (by simpa using h.words :
    Through m path (s.raw ++ []))
  exact tail

/-- A wide cell before the first NUL cannot be accepted by truncation. -/
theorem reject_wide {m : Memory} {path mode n} (nonzero : ∀ i < n, m (path + i) ≠ 0)
    (wide : 255 < m (path + n)) : pathname m path mode = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro s ok
  have h := (pathname_exact.mp ok).words
  suffices ∀ bs, Through m path bs → False from this _ h
  clear h ok s
  intro bs
  induction bs generalizing path n with
  | nil =>
    intro z
    rw [Through] at z
    cases n with
    | zero => rw [Nat.add_zero, z] at wide; contradiction
    | succ n => exact nonzero 0 (Nat.zero_lt_succ _) z
  | cons b bs ih =>
    intro words
    rw [Through] at words
    cases n with
    | zero =>
      rw [Nat.add_zero, words.1] at wide
      exact Nat.not_lt.mpr (Nat.le_of_lt_succ b.toNat_lt) wide
    | succ n =>
      rw [← Nat.add_assoc, Nat.add_right_comm] at wide
      apply ih _ wide words.2.2
      intro i hi
      rw [Nat.add_right_comm, Nat.add_assoc]
      exact nonzero (i + 1) (by omega)

/-- Command 6 with width 1 decodes byte values exactly. -/
theorem unpack_codes (bs : Bytes) : HostPacking.unpack 1 bs bs.length = codes bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, HostPacking.unpack]
    change b.toNat :: HostPacking.unpack 1 bs bs.length = b.toNat :: codes bs
    rw [ih]

theorem pack_codes (bs : Bytes) : HostPacking.pack 1 (codes bs) = some bs := by
  rw [← unpack_codes]
  exact HostPacking.pack_unpack (by decide) (by simp)

private theorem Through.front {m p a b} (words : Through m p (a ++ b)) :
    cells m p a.length = codes a := by
  induction a generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, Through] at words
    rw [List.length_cons, cells_succ, words.1, ih words.2.2]; rfl

/-- Only the copied prefix below the new terminator is used. When the
slash was absent, the host replaces the first cell by `.` instead. -/
def pathWords (m : Memory) (path mode : Nat) (s : Parts) : List Nat :=
  if mode ≤ 2 then cells m path (s.raw.length + 1) else
    let p := 60000 + (path + s.dir.length) - path
    (if p = 60000 then [46] else cells m path (p - 60000)) ++ [0]

/-- Candidate `pack_name` span from the unmodified caller memory. -/
def nameWords (m : Memory) (path : Nat) (s : Parts) : List Nat :=
  cells m (path + s.dir.length) (path + s.raw.length - (path + s.dir.length) + 1)

/-- No embedded NUL is introduced by the split or fallback. The packed
spans, including their terminators, fit in the 1000-word slots. -/
theorem Valid.packed_bounds {m path mode s} (ok : Valid m path mode s) :
    0 ∉ s.raw ∧ 0 ∉ s.parent ∧ 0 ∉ s.name ∧
    s.raw.length + 1 ≤ 4096 ∧ s.parent.length + 1 ≤ 4096 ∧ s.name.length + 1 ≤ 256 := by
  have clean := (through_exact.mp ok.words).1
  have len := ok.window.2.1
  have small := ok.legal.2.1
  refine ⟨clean, ?_, ?_, by omega, ?_, by omega⟩
  · unfold Parts.parent
    split
    · decide
    · exact fun h => clean (List.mem_append_left _ h)
  · exact fun h => clean (List.mem_append_right _ h)
  · rw [Parts.raw, List.length_append] at len
    unfold Parts.parent
    split
    · decide
    · omega

/-- Exact command-5 inputs and results, including the NUL. The second
transfer is only requested on the write branch. -/
theorem pack_path {m path mode s} (ok : pathname m path mode = some s) :
    HostPacking.pack 1 (pathWords m path mode s) =
      some ((if mode ≤ 2 then s.raw else s.parent) ++ [0]) ∧
    HostPacking.pack 1 (nameWords m path s) = some (s.name ++ [0]) := by
  have words := (pathname_exact.mp ok).words
  have base : Through m (path + s.dir.length) s.name := Through.suffix words
  constructor
  · unfold pathWords
    split
    · rw [(through_exact.mp words).2, pack_codes]
    · have offset : 60000 + (path + s.dir.length) - path = 60000 + s.dir.length := by omega
      simp only [offset, Nat.add_eq_left, Nat.add_sub_cancel_left, List.length_eq_zero_iff,
        Through.front (a := s.dir) (b := s.name) words, Parts.parent]
      split
      · exact pack_codes [46, 0]
      · have packed := pack_codes (s.dir ++ [0])
        rw [codes, List.map_append] at packed
        exact packed
  · unfold nameWords
    rw [Parts.raw, List.length_append, ← Nat.add_assoc, Nat.add_sub_cancel_left,
      (through_exact.mp base).2, pack_codes]

end FormLang.Stage2.HostPath
