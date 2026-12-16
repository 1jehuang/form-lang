import FormLang.Stage2.NamedControlCore

/-!
# Two passes over named scalar control records

`mark` writes nonzero *word pointers* while walking source lines. `number`
writes the table at +100000, including the end. Only the `uses` field is a
symbolic jump: the gate's [7,0,2,0] is copied unmodified. `patch` checks the
label field and subtracts *row numbers*. The target specification below is
instead a prefix size in the source. Labels on distinct names may coincide.
-/
namespace FormLang.Stage2.NamedControl
open Isa
open NamedParse (Bytes)

variable {n : Nat} {p q : List (Cmd n)} {x : Bytes}

def labels (p : List (Cmd n)) : List Bytes := p.filterMap Cmd.binds

def references (p : List (Cmd n)) : List Bytes := p.filterMap Cmd.uses

def locate (k : Nat) : List (Cmd n) → Bytes → Option Nat
  | [], _ => none
  | l :: ls, x => if l.binds = some x then some k else locate (k + l.width) ls x

def target (p : List (Cmd n)) (x : Bytes) : Nat := (locate 0 p x).getD 0

theorem locate_none (k : Nat) : locate k p x = none ↔ x ∉ labels p := by
  induction p generalizing k with
  | nil => simp [locate, labels]
  | cons l p ih =>
    rw [locate, labels, List.filterMap_cons]
    cases h : l.binds with
    | none => simp only [reduceCtorEq, ↓reduceIte]; exact ih _
    | some y =>
      by_cases same : y = x
      · simp [same]
      · simp only [Option.some.injEq, same, ↓reduceIte, List.mem_cons, Ne.symm same,
          false_or]
        exact ih _

theorem locate_bound {k i : Nat} (hit : locate k p x = some i) : k ≤ i ∧ i ≤ k + size p := by
  induction p generalizing k with
  | nil => contradiction
  | cons l p ih =>
    rw [locate] at hit
    rw [size]
    split at hit
    · cases hit; omega
    · have := ih hit; omega

theorem target_bound (p : List (Cmd n)) (x : Bytes) : target p x ≤ size p := by
  unfold target
  cases h : locate 0 p x with
  | none => exact Nat.zero_le _
  | some i => simpa using (locate_bound h).2

theorem label_mem : x ∈ labels p ↔ Cmd.label x ∈ p := by
  rw [labels, List.mem_filterMap]
  constructor
  · rintro ⟨l, mem, h⟩
    cases l <;> simp [Cmd.binds] at h
    exact h ▸ mem
  · intro h; exact ⟨_, h, rfl⟩

private theorem locate_append (k : Nat) (absent : x ∉ labels p) :
    locate k (p ++ q) x = locate (k + size p) q x := by
  induction p generalizing k with
  | nil => rfl
  | cons l p ih =>
    rw [labels, List.mem_filterMap] at absent
    have miss : l.binds ≠ some x := fun h => absent ⟨l, by simp, h⟩
    have tail : x ∉ labels p := by
      rw [labels, List.mem_filterMap]
      rintro ⟨a, mem, yes⟩
      exact absent ⟨a, .tail _ mem, yes⟩
    rw [List.cons_append, locate, ite_eq_right miss, ih _ tail, size, Nat.add_assoc]

/-- This includes the first instruction, a zero-displacement self-edge,
multiple consecutive labels and a definition at the exact end. -/
theorem target_eq (pre post : List (Cmd n)) (x : Bytes)
    (distinct : (labels (pre ++ .label x :: post)).Nodup) :
    target (pre ++ .label x :: post) x = size pre := by
  have fresh : x ∉ labels pre := by
    rw [labels, List.filterMap_append, List.nodup_append] at distinct
    intro mem
    exact distinct.2.2 x mem x (List.mem_filterMap.mpr ⟨_, .head _, rfl⟩) rfl
  rw [target, locate_append _ fresh, Nat.zero_add, locate, Cmd.binds, ite_eq_left rfl]; rfl

/-- `[name+4]`, independent from `[name+3]` used by the scalar register
resolver. The address of row zero is not the missing-label sentinel. -/
abbrev Table := Bytes → Nat

def ptr (i : Nat) := 10000 + 4 * i

def mark (t : Table) (k : Nat) : List (Cmd n) → Option Table
  | [] => some t
  | l :: ls =>
    match l.binds with
    | none => mark t (k + l.width) ls
    | some x => if t x = 0 then
        mark (fun y => if y = x then ptr k else t y) (k + l.width) ls
      else none

def overlay (t : Table) (k : Nat) (p : List (Cmd n)) : Table :=
  fun x => (locate k p x).elim (t x) ptr

def fields (p : List (Cmd n)) : Table := overlay (fun _ => 0) 0 p

private theorem overlay_bind (l : Cmd n) (binds : l.binds = some x)
    (fresh : x ∉ labels p) (t : Table) (k : Nat) :
    overlay (fun y => if y = x then ptr k else t y) (k + l.width) p = overlay t k (l :: p) := by
  funext y
  by_cases same : y = x
  · subst y
    simp [overlay, (locate_none _).mpr fresh, locate, binds]
  · simp [overlay, locate, binds, same, Ne.symm same]

/-- Incremental duplicate checks against all earlier definitions are
necessary and sufficient. This works also for a nonempty initial table. -/
theorem mark_iff (t u : Table) (k : Nat) (p : List (Cmd n)) :
    mark t k p = some u ↔ (labels p).Nodup ∧ (∀ x ∈ labels p, t x = 0) ∧ u = overlay t k p := by
  induction p generalizing t k with
  | nil => simp [mark, labels, show overlay t k ([] : List (Cmd n)) = t from rfl, eq_comm]
  | cons l p ih =>
    rw [mark]
    cases h : l.binds with
    | none =>
      have step : overlay t k (l :: p) = overlay t (k + l.width) p := by
        funext y; simp [overlay, locate, h]
      rw [step, show labels (l :: p) = labels p by simp [labels, h]]
      exact ih t _
    | some x =>
      rw [show labels (l :: p) = x :: labels p by simp [labels, h],
        List.nodup_cons, List.forall_mem_cons]
      dsimp only
      split
      · rename_i clear
        rw [ih]
        constructor
        · rintro ⟨nd, free, rfl⟩
          have fresh : x ∉ labels p := by
            intro mem
            have bad := free x mem
            simp [ptr] at bad
          refine ⟨⟨fresh, nd⟩, ⟨clear, ?_⟩, overlay_bind l h fresh t k⟩
          intro y mem
          simpa only [ite_eq_right (show y ≠ x by rintro rfl; contradiction)] using free y mem
        · rintro ⟨⟨fresh, nd⟩, ⟨_, free⟩, rfl⟩
          refine ⟨nd, ?_, (overlay_bind l h fresh t k).symm⟩
          intro y mem
          rw [ite_eq_right (by rintro rfl; contradiction), free y mem]
      · rename_i dirty; simp [dirty]

theorem first_pass (p : List (Cmd n)) (t : Table) :
    mark (fun _ => 0) 0 p = some t ↔ (labels p).Nodup ∧ t = fields p := by
  simp [mark_iff, fields]

theorem field_zero : fields p x = 0 ↔ x ∉ labels p := by
  rw [← locate_none 0, fields, overlay]
  cases locate 0 p x <;> simp [ptr]

theorem field_ptr (hit : x ∈ labels p) : fields p x = ptr (target p x) := by
  unfold fields overlay target
  cases h : locate 0 p x with
  | none => exact False.elim ((locate_none _).mp h hit)
  | some i => rfl

/-- The index loop writes `last + 1` entries. Its unused cells are never read. -/
def number : Nat → Nat → Nat
  | 0 => upd (fun _ => 0) (ptr 0 + 100000) 0
  | k+1 => upd (number k) (ptr (k+1) + 100000) (k+1)

theorem number_at {last i : Nat} (bound : i ≤ last) : number last (ptr i + 100000) = i := by
  induction last with
  | zero => have : i = 0 := by omega
            subst i; rfl
  | succ k ih =>
    rw [number, upd]; split
    · rename_i h; unfold ptr at h; omega
    · rename_i h; unfold ptr at h; exact ih (by omega)

/-- The sign field is zero also for a jump to its own address. -/
def displacement (last p dest : Nat) : Nat × Nat :=
  if dest < p then (1, number last (p + 100000) - number last (dest + 100000))
  else (0, number last (dest + 100000) - number last (p + 100000))

theorem displacement_eq {last k i : Nat} (atRow : k ≤ last) (within : i ≤ last) :
    displacement last (ptr k) (ptr i) = encInt ((i : Int) - k) := by
  rw [displacement, number_at atRow, number_at within, encInt]
  unfold ptr
  split <;> split <;> simp <;> omega

/-- `row` aborts on a zero field, including for an untaken conditional. -/
def patch (last k dest : Nat) : Option Instr :=
  if dest = 0 then none else
    let d := displacement last (ptr k) dest
    some (.jmp (decInt d.1 d.2))

theorem patch_rows {last k i : Nat} (atRow : k < last) (within : i ≤ last) :
    patch last k (ptr i) = some (.jmp ((i : Int) - k)) ∧
    encode (.jmp ((i : Int) - k)) =
      if i < k then [7, 1, k-i, 0] else [7, 0, i-k, 0] := by
  constructor
  · rw [patch, ite_eq_right (show ptr i ≠ 0 by unfold ptr; omega),
      displacement_eq (Nat.le_of_lt atRow) within]; simp [decInt_encInt]
  · rw [encode, ← displacement_eq (Nat.le_of_lt atRow) within,
      displacement, number_at (Nat.le_of_lt atRow), number_at within]
    simp [ptr]; split <;> rfl

end FormLang.Stage2.NamedControl
