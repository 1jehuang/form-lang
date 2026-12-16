import FormLang.Stage2.NamedControlRun
import FormLang.Stage2.NamedScalar

/-!
# Whole-image facts, including unreachable control records

All scalar instructions have physical homes. Every short branch is a +2
followed immediately by a jump, and every direct target is in the closed
range `[0, length]`. In particular each image word fits a host u64 cell.
-/
namespace FormLang.Stage2.NamedControl
open Isa
open NamedScalar (Line sysA)
open NamedParse (Bytes)

variable {n : Nat} {p : List (Cmd n)} {code : List Instr} {last k : Nat}

/-- Bounds at a particular instruction and its following suffix. -/
def RowOK (last k : Nat) (tail : List Instr) : Instr → Prop
  | .basic b => NativePass.Admitted (.basic b)
  | .bz r d => r ≤ 26 ∧ d = 2 ∧ k + 2 ≤ last ∧ ∃ j, tail.head? = some (.jmp j)
  | .jmp d => 0 ≤ (k : Int) + d ∧ (k : Int) + d ≤ last

def Bounds (last k : Nat) : List Instr → Prop
  | [] => True
  | i :: tail => RowOK last k tail i ∧ Bounds last (k+1) tail

theorem Bounds.append {xs ys : List Instr} (first : Bounds last k xs)
    (rest : Bounds last (k + xs.length) ys) : Bounds last k (xs ++ ys) := by
  induction xs generalizing k with
  | nil => exact rest
  | cons i xs ih =>
    rw [Bounds] at first
    rw [List.cons_append, Bounds]
    refine ⟨?_, ih first.2 ?_⟩
    · cases i with
      | basic | jmp => exact first.1
      | bz r d =>
        obtain ⟨reg, off, bound, j, head⟩ := first.1
        exact ⟨reg, off, bound, j, by cases xs <;> simp_all⟩
    · rw [show k + 1 + xs.length = k + (i :: xs).length by simp; omega]; exact rest

theorem Bounds.get (h : Bounds last k code) (i : Nat) (atRow : i < code.length) :
    RowOK last (k+i) (code.drop (i+1)) code[i] := by
  induction code generalizing k i with
  | nil => contradiction
  | cons x xs ih =>
    rw [Bounds] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [List.getElem_cons_succ, List.drop_succ_cons, show k + (i+1) = k+1+i by omega]
      exact ih h.2 i (Nat.lt_of_succ_lt_succ atRow)

private def BasicOK (bs : List Basic) := ∀ b ∈ bs, NativePass.Admitted (.basic b)

theorem basic_bounds (bs : List Basic) (ok : ∀ b ∈ bs, NativePass.Admitted (.basic b)) :
    Bounds last k (bs.map Instr.basic) := by
  induction bs generalizing k with
  | nil => trivial
  | cons b bs ih =>
    have both := List.forall_mem_cons.mp ok
    exact ⟨both.1, ih both.2⟩

private theorem arith_bounds (c : Cmp) (k i j : Nat) (room : k + c.slots ≤ 27)
    (x : i < k) (y : j < k) : BasicOK (c.calc k i j) := by
  have slots : c.slots = if c.both then 2 else 1 := by cases c <;> rfl
  rw [slots] at room
  have main : k ≤ 26 := by split at room <;> omega
  have operands (a b : Nat) (ha : a ≤ 26) (hb : b ≤ 26) : BasicOK (.sub k a b ::
      if c.both then [.sub (k+1) b a, .add k k (k+1)] else []) := by
    rw [BasicOK, List.forall_mem_cons]
    refine ⟨⟨main, ha, hb⟩, ?_⟩
    split
    · rename_i both
      rw [ite_eq_left both] at room
      have spare : k+1 ≤ 26 := by omega
      rw [List.forall_mem_cons, List.forall_mem_singleton]
      exact ⟨⟨spare, hb, ha⟩, main, main, spare⟩
    · simp
  rw [Cmp.calc]
  by_cases swapped : c.tag = 60 ∨ c.tag = 162
  · rw [ite_eq_left swapped]; exact operands j i (by omega) (by omega)
  · rw [ite_eq_right swapped]; exact operands i j (by omega) (by omega)

private theorem test_bounds (homes : n ≤ 26) (a : Test n)
    (limits : n + a.need ≤ 27 ∧ a.depth ≤ 16) :
    a.tmp ≤ 26 ∧ BasicOK (a.operands ++ a.arith) := by
  have available : a.tmp + a.cmp.slots ≤ 27 := by
    rw [a.tmp_eq]; unfold Test.need at limits; omega
  have nonzero : 0 < a.cmp.slots := by cases a.cmp <;> decide
  have operands : BasicOK a.operands := by
    have pair := (Line.store a.lhs a.rhs).admitted homes (by
      simp only [Test.need] at limits; simp only [Line.need]; omega)
    exact (List.forall_mem_append.mp pair).1
  exact ⟨by omega, List.forall_mem_append.mpr
    ⟨operands, arith_bounds _ _ _ _ available a.live.2.1 a.live.2.2⟩⟩

private theorem gate_bounds (inv : Bool) {r k dest : Nat} (reg : r ≤ 26) (endp : dest ≤ last)
    (room : k + (gate inv r).length + 1 ≤ last) :
    Bounds last k (gate inv r ++ [edge (k + (gate inv r).length) dest]) := by
  cases inv <;> simp [Bounds, gate, RowOK, edge, reg] at room ⊢ <;> omega

/-- A single statement in an arbitrary layout. Unlike scalar file admission,
this works even with zero register declarations. -/
theorem emit_bounds (homes : n ≤ 26) (l : Cmd n) (limits : n + l.need ≤ 27 ∧ l.depth ≤ 16)
    (addr : Bytes → Nat) (within : ∀ x, addr x ≤ last) (room : k + l.width ≤ last) :
    Bounds last k (l.emit addr k) := by
  cases l with
  | label => trivial
  | jump x =>
    have := within x
    simp [Cmd.emit, Cmd.fixed, Cmd.uses, Bounds, RowOK, edge]; omega
  | scalar l => exact basic_bounds _ (l.admitted homes limits.1)
  | branch a x =>
    obtain ⟨reg, good⟩ := test_bounds homes a limits
    change Bounds _ _ (a.fixed ++ [edge (k + a.fixed.length) (addr x)])
    rw [Test.fixed, List.append_assoc, List.length_append, ← Nat.add_assoc]
    apply (basic_bounds _ good).append
    apply gate_bounds _ reg (within x)
    simp only [Cmd.width, Cmd.fixed, Cmd.uses, Option.isSome_some, ↓reduceIte,
      Test.fixed, List.length_append] at room
    omega

private theorem all_bounds (ok : Valid p) (q : List (Cmd n)) (inside : ∀ l ∈ q, l ∈ p)
    (room : k + size q ≤ size p) : Bounds (size p) k (emitFrom (target p) k q) := by
  induction q generalizing k with
  | nil => trivial
  | cons l q ih =>
    rw [List.forall_mem_cons] at inside
    rw [size] at room
    rw [emitFrom]
    apply (emit_bounds ok.homes l (ok.limits _ inside.1) (target p) (target_bound p) (by omega)).append
    rw [Cmd.length_emit]; exact ih inside.2 (by omega)

/-- The downstream relocation checks consume only the whole-image row
bound and the individual row checks. This also permits fence placeholders. -/
def Certified (code : List Instr) : Prop := code.length < 16384 ∧ Bounds code.length 0 code

theorem record_bounds (ok : lower p = some code) : Certified code := by
  obtain ⟨valid, rfl⟩ := lower_iff.mp ok
  rw [Certified, length_render]
  exact ⟨valid.room, all_bounds valid p (fun _ h => h) (by simp)⟩

theorem Certified.row_ok (ok : Certified code) (i : Nat) (atRow : i < code.length) :
    RowOK code.length i (code.drop (i+1)) code[i] := by
  simpa only [Nat.zero_add] using ok.2.get i atRow

theorem row_ok (ok : lower p = some code) (i : Nat) (atRow : i < code.length) :
    RowOK code.length i (code.drop (i+1)) code[i] := (record_bounds ok).row_ok i atRow

private theorem row_words {i : Instr} (atRow : k < code.length) (small : code.length < 16384)
    (good : RowOK code.length k (code.drop (k+1)) i) : ∀ w ∈ encode i, w < 2^64 := by
  intro w hw
  cases i with
  | basic b =>
    cases b <;> simp [RowOK, NativePass.Admitted, NativeCompiler.Supported, encode] at good hw <;> omega
  | bz r d =>
    obtain ⟨reg, rfl, _⟩ := good
    simp [encode, encInt] at hw; omega
  | jmp d =>
    simp only [RowOK] at good
    simp [encode, encInt] at hw; split at hw <;> omega

theorem Certified.image_words (ok : Certified code) : ∀ w ∈ assemble code, w < 2^64 := by
  intro w hw
  obtain ⟨i, hi, field⟩ := List.mem_flatMap.mp hw
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
  exact row_words hk ok.1 (ok.row_ok k hk) w field

theorem Certified.sysA_words (ok : Certified code) : Validated.WordsFit (sysA code) := by
  intro w hw
  simp [NamedScalar.lex_sysA] at hw
  rcases hw with rfl | mem
  · have := ok.1; omega
  · exact ok.image_words w mem

theorem image_words (ok : lower p = some code) : ∀ w ∈ assemble code, w < 2^64 :=
  (record_bounds ok).image_words

theorem sysA_words (ok : lower p = some code) : Validated.WordsFit (sysA code) :=
  (record_bounds ok).sysA_words

end FormLang.Stage2.NamedControl
