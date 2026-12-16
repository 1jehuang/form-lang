import FormLang.Stage2.NamedControlLabels

/-!
# Named scalar lowering with both forward and backward references

The executable algorithm in `lower` has no precomputed targets. `render`
is its mathematical specification. Neither needs an iteration to a fixed
point because a symbolic jump is always one row. The byte span checks
on the input and the resulting Sys block belong to `compile`, not `lower`.
-/
namespace FormLang.Stage2.NamedControl
open Isa
open NamedParse (Bytes)

variable {n : Nat} {p q : List (Cmd n)} {code : List Instr} {x : Bytes}

/-- A spec-level relative edge. `k` is the row of the jump itself. -/
def edge (k dest : Nat) : Instr := .jmp ((dest : Int) - k)

def Cmd.emit (l : Cmd n) (addr : Bytes → Nat) (k : Nat) : List Instr :=
  match l.uses with
  | none => l.fixed
  | some x => l.fixed ++ [edge (k + l.fixed.length) (addr x)]

def emitFrom (addr : Bytes → Nat) (k : Nat) : List (Cmd n) → List Instr
  | [] => []
  | l :: ls => l.emit addr k ++ emitFrom addr (k + l.width) ls

def render (p : List (Cmd n)) : List Instr := emitFrom (target p) 0 p

theorem Cmd.length_emit (l : Cmd n) (addr : Bytes → Nat) (k : Nat) :
    (l.emit addr k).length = l.width := by
  unfold emit width; cases l.uses <;> simp

theorem length_emitFrom (addr : Bytes → Nat) (k : Nat) (p : List (Cmd n)) :
    (emitFrom addr k p).length = size p := by
  induction p generalizing k <;> simp [size, emitFrom, Cmd.length_emit, *]

theorem length_render (p : List (Cmd n)) : (render p).length = size p := length_emitFrom ..

theorem emitFrom_append (addr : Bytes → Nat) (k : Nat) (p q : List (Cmd n)) :
    emitFrom addr k (p ++ q) = emitFrom addr k p ++ emitFrom addr (k + size p) q := by
  induction p generalizing k <;> simp [emitFrom, size, Nat.add_assoc, *]

theorem code_at {pre post : List (Cmd n)} {l : Cmd n} (atLine : p = pre ++ l :: post) :
    CodeAt (render p) (size pre) (l.emit (target p) (size pre)) := by
  refine ⟨emitFrom (target p) 0 pre, emitFrom (target p) (size pre + l.width) post, ?_, ?_⟩
  · conv => lhs; unfold render; arg 3; rw [atLine]
    rw [emitFrom_append, Nat.zero_add, emitFrom]
  · rw [length_emitFrom]

/-- The second pass does not patch the other jumps hidden in `fixed`.
Those are [7,0,2,0], whose name field is already zero. -/
def Cmd.link (l : Cmd n) (t : Table) (last k : Nat) : Option (List Instr) :=
  match l.uses with
  | none => some l.fixed
  | some x => (patch last (k + l.fixed.length) (t x)).map fun i => l.fixed ++ [i]

def linkFrom (t : Table) (last k : Nat) : List (Cmd n) → Option (List Instr)
  | [] => some []
  | l :: ls => (l.link t last k).bind fun head =>
      (linkFrom t last (k + l.width) ls).map (head ++ ·)

/-- A command's register table need not be the one used for computing
layout. Linking uses only the row count and label fields of that layout. -/
theorem link_iff {m : Nat} (l : Cmd m) (k : Nat) (room : k + l.width ≤ size p) :
    l.link (fields p) (size p) k = some code ↔
      (∀ x, l.uses = some x → x ∈ labels p) ∧ code = l.emit (target p) k := by
  unfold Cmd.link Cmd.emit
  cases use : l.uses with
  | none => simp [eq_comm]
  | some x =>
    have atRow : k + l.fixed.length < size p := by
      simp only [Cmd.width, use, Option.isSome_some, ↓reduceIte] at room
      omega
    by_cases hit : x ∈ labels p
    · simp [field_ptr hit, (patch_rows atRow (target_bound p x)).1, hit, edge, eq_comm]
    · simp [field_zero.mpr hit, patch, hit]

theorem second_pass (k : Nat) (room : k + size q ≤ size p) :
    linkFrom (fields p) (size p) k q = some code ↔
      (∀ x ∈ references q, x ∈ labels p) ∧ code = emitFrom (target p) k q := by
  unfold references
  rw [List.forall_mem_filterMap]
  induction q generalizing k code with
  | nil => simp [linkFrom, emitFrom, eq_comm]
  | cons l q ih =>
    rw [size] at room
    rw [linkFrom, emitFrom, List.forall_mem_cons, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨head, ok, more⟩
      obtain ⟨tail, rest, rfl⟩ := Option.map_eq_some_iff.mp more
      obtain ⟨one, rfl⟩ := (link_iff l k (by omega)).mp ok
      obtain ⟨others, rfl⟩ := (ih _ (by omega)).mp rest
      exact ⟨⟨one, others⟩, rfl⟩
    · rintro ⟨⟨one, others⟩, rfl⟩
      exact ⟨_, (link_iff l k (by omega)).mpr ⟨one, rfl⟩,
        Option.map_eq_some_iff.mpr ⟨_, (ih _ (by omega)).mpr ⟨others, rfl⟩, rfl⟩⟩

/-- In particular, the final `next_line` PC guard is strict and `finish`
rejects an empty program even with one or more label declarations. -/
structure Valid (p : List (Cmd n)) : Prop where
  nonempty : 0 < n
  homes : n ≤ 26
  body : 0 < size p
  room : size p < 16384
  limits : ∀ l ∈ p, n + l.need ≤ 27 ∧ l.depth ≤ 16
  distinct : (labels p).Nodup
  bound : ∀ x ∈ references p, x ∈ labels p

def lower (p : List (Cmd n)) : Option (List Instr) :=
  if 0 < n ∧ n ≤ 26 ∧ ptr (size p) ≠ 10000 ∧ ptr (size p) < 75536 ∧ p.all Cmd.ok then
    (mark (fun _ => 0) 0 p).bind fun t => linkFrom t (size p) 0 p
  else none

theorem lower_iff : lower p = some code ↔ Valid p ∧ code = render p := by
  unfold lower
  constructor
  · intro ok
    split at ok
    · rename_i guard
      obtain ⟨pos, homes, body, room, limits⟩ := guard
      obtain ⟨t, one, two⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨nd, rfl⟩ := (first_pass p t).mp one
      obtain ⟨all, eq⟩ := (second_pass 0 (by simp)).mp two
      unfold ptr at body room
      exact ⟨⟨pos, homes, by omega, by omega,
        fun l mem => (l.ok_iff homes).mp (List.all_eq_true.mp limits l mem), nd, all⟩, eq⟩
    · contradiction
  · rintro ⟨⟨pos, homes, body, room, limits, nd, all⟩, rfl⟩
    have ok : p.all Cmd.ok := List.all_eq_true.mpr fun l mem => (l.ok_iff homes).mpr (limits l mem)
    rw [ite_eq_left ⟨pos, homes, by unfold ptr; omega, by unfold ptr; omega, ok⟩,
      (first_pass p _).mpr ⟨nd, rfl⟩, Option.bind_some]
    exact (second_pass 0 (by simp)).mpr ⟨all, rfl⟩

theorem lower_reject : lower p = none ↔ ¬Valid p := by
  simp [Option.eq_none_iff_forall_ne_some, lower_iff]

theorem duplicate (bad : ¬(labels p).Nodup) : lower p = none :=
  lower_reject.mpr fun ok => bad ok.distinct

theorem undefined_label (ref : x ∈ references p) (missing : x ∉ labels p) : lower p = none :=
  lower_reject.mpr fun ok => missing (ok.bound x ref)

theorem no_scratch {l : Cmd n} (mem : l ∈ p) (bad : 27 < n + l.need) : lower p = none :=
  lower_reject.mpr fun ok => Nat.not_lt_of_ge (ok.limits l mem).1 bad

theorem no_rows (empty : ∀ l ∈ p, ∃ x, l = .label x) : lower p = none :=
  lower_reject.mpr fun ok => Nat.ne_of_gt ok.body ((zero_size _).mpr empty)

theorem bad_count (bad : n = 0 ∨ 26 < n ∨ 16384 ≤ size p) : lower p = none := by
  apply lower_reject.mpr
  rintro ⟨_, _, _, _, _, _, _⟩
  omega

theorem Valid.pcs (ok : Valid p) {i : Nat} (bound : i ≤ size p) :
    10000 ≤ ptr i ∧ ptr i < 75536 ∧ ptr i + 100000 < 175536 := by
  have := ok.room; unfold ptr; omega

/-- Both directions and the endpoint are allowed. The magnitude is bounded
by the full number of rows, with no assumption about relative distances. -/
theorem jump_at {pre post : List (Cmd n)} {l : Cmd n} (ok : lower p = some code)
    (atLine : p = pre ++ l :: post) (ref : l.uses = some x) :
    let k := size pre + l.fixed.length
    let i := target p x
    k < code.length ∧ i ≤ code.length ∧
    fetch code k = some (edge k i) ∧
    encode (edge k i) = (if i < k then [7, 1, k-i, 0] else [7, 0, i-k, 0]) ∧
    ∃ before after, p = before ++ .label x :: after ∧ i = size before := by
  obtain ⟨valid, rfl⟩ := lower_iff.mp ok
  have used : x ∈ references p := List.mem_filterMap.mpr ⟨l, by rw [atLine]; simp, ref⟩
  obtain ⟨before, after, eq⟩ := List.mem_iff_append.mp (label_mem.mp (valid.bound x used))
  have atRow : size pre + l.fixed.length < size p := by
    rw [atLine, size_append, size, Cmd.width, ref]; simp; omega
  have chunk := code_at atLine
  rw [Cmd.emit, ref] at chunk
  dsimp only
  rw [length_render]
  refine ⟨atRow, target_bound _ _, ?_, (patch_rows atRow (target_bound p x)).2, before, after, eq, ?_⟩
  · rw [Int.natCast_add]; exact chunk.right.one
  · rw [eq]; exact target_eq _ _ _ (eq ▸ valid.distinct)

end FormLang.Stage2.NamedControl
