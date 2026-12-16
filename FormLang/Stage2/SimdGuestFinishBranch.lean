import FormLang.Stage2.SimdGuestFrame

/-!
# Slot 37: one iteration of the relocation pass

The address in a pending control row is an old absolute PC. The guest
checks it and reads its one-based marker before choosing the field and
sign of the new displacement. This is a path through the resolved guest,
not an update of an abstract instruction list.
-/
namespace FormLang.Stage2.SimdGuest.FinishPass
open Simd.Relocation SelfHost SelfHost.Stage1

variable {p : List Row} {i k j d q : Nat} {s t : St} {xs : List Nat}

structure Ready (p : List Row) (i : Nat) (s : St) : Prop where
  active : s.regs R.j ≠ s.regs R.out
  index : s.regs R.i = i
  pc : s.regs R.pc = (reserve p).length
  map : At s.mem 8900000 (markers p)

/-- The only temporary used is `k`, and no other row is touched. -/
structure Effect (s t : St) (xs : List Nat) : Prop where
  row : At t.mem (s.regs R.j) xs
  regs : ∀ r, r ≠ R.k → t.regs r = s.regs r
  frame : ∀ a, a < s.regs R.j ∨ s.regs R.j + 4 ≤ a → t.mem a = s.mem a

private theorem overwrite (s : St) (a b : Nat) :
    setReg (setReg s R.k a) R.k b = setReg s R.k b := by
  apply NamedScalar.State.ext
  · funext r
    by_cases h : r = R.k <;> simp [setReg, h]
  · rfl

/-- Stop just before the opcode and sign tests, with the compact target
in `k`. `lookup_iff` recovers the actual memory read, also at the terminal. -/
private theorem resolvePC (h : Ready p i s) (hit : lookup p k = some j) :
    Run B.resolve (setReg s R.k k) (B.resolve.drop 5) (setReg s R.k j) := by
  obtain ⟨pos, le, rfl⟩ := lookup_iff.mp hit
  have nz := oldPC_strict pos le
  rw [oldPC_zero] at nz
  have bound := oldPC_le le
  have read : s.mem (8900000 + oldPC p j) = j + 1 := by
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp (marker_boundary le)
    exact (h.map _ lt).trans eq
  apply Run.no
  · exact decide_eq_false (Nat.ne_of_gt nz)
  apply Run.no
  · exact decide_eq_false (show ¬oldPC p j > s.regs R.pc by rw [h.pc]; omega)
  apply Run.assign
  change Run (B.resolve.drop 3) (setReg (setReg s R.k (oldPC p j)) R.k
    (s.mem (8900000 + oldPC p j))) _ _
  rw [read, overwrite]
  apply Run.no
  · exact decide_eq_false (Nat.succ_ne_zero j)
  apply Run.assign
  change Run (B.resolve.drop 5) (setReg (setReg s R.k (j+1)) R.k j) _ _
  rw [overwrite]
  exact .refl

private theorem writeEffect {a : Nat} (lt : a < 4)
    (row : At (Isa.upd s.mem (s.regs R.j + a) q) (s.regs R.j) xs) :
    Effect s (store (setReg s R.k j) (s.regs R.j + a) q) xs := by
  refine ⟨row, fun r ne => ite_eq_right ne, fun x out => ?_⟩
  exact ite_eq_right (show x ≠ s.regs R.j + a by omega)

private theorem conditional (h : Ready p i s)
    (mem : At s.mem (s.regs R.j) [6, d, 0, k]) (hit : lookup p k = some (i+q)) :
    ∃ t, Run B.branch s B.next t ∧ Effect s t [6, d, 0, q] := by
  simp only [At_cons, At_nil, and_true] at mem
  obtain ⟨op, reg, unused, addr⟩ := mem
  have enter : Run B.branch s B.resolve (setReg s R.k k) := by
    apply Run.no
    · exact decide_eq_false h.active
    apply Run.yes (l := .conditional)
    · exact decide_eq_true op
    apply Run.assign
    apply Run.label
    change Run B.resolve (setReg s R.k (s.mem (s.regs R.j + 3))) _ _
    rw [addr]
    exact .refl
  refine ⟨_, (enter.trans (resolvePC h hit)).trans ?_,
    writeEffect (j := i+q) (a := 3) (q := q) (by decide) ?_⟩
  · apply Run.yes (l := .forward)
    · exact decide_eq_true op
    apply Run.no
    · exact decide_eq_false (show ¬i + q < s.regs R.i by rw [h.index]; omega)
    apply Run.store
    apply Run.label
    change Run B.next (store (setReg s R.k (i+q)) (s.regs R.j + 3) (i+q - s.regs R.i)) _ _
    rw [h.index, Nat.add_sub_cancel_left]
    exact .refl
  · simp [At_cons, op, reg, unused]

private theorem jump (h : Ready p i s) (mem : At s.mem (s.regs R.j) [7, d, k, 0])
    (hit : lookup p k = some j)
    (dir : if d = 1 then j < i ∧ q = i - j else i ≤ j ∧ q = j - i) :
    ∃ t, Run B.branch s B.next t ∧ Effect s t [7, d, q, 0] := by
  simp only [At_cons, At_nil, and_true] at mem
  obtain ⟨op, sign, addr, unused⟩ := mem
  have ne : s.mem (s.regs R.j) ≠ 6 := by rw [op]; decide
  have enter : Run B.branch s B.resolve (setReg s R.k k) := by
    apply Run.no
    · exact decide_eq_false h.active
    apply Run.no
    · exact decide_eq_false ne
    apply Run.no
    · exact decide_eq_false (not_not_intro op)
    apply Run.assign
    apply Run.jump (l := .resolve)
    change Run B.resolve (setReg s R.k (s.mem (s.regs R.j + 2))) _ _
    rw [addr]
    exact .refl
  refine ⟨_, (enter.trans (resolvePC h hit)).trans ?_,
    writeEffect (j := j) (a := 2) (q := q) (by decide) ?_⟩
  · apply Run.no
    · exact decide_eq_false ne
    split at dir
    · rename_i back
      apply Run.yes (l := .back)
      · exact decide_eq_true (sign.trans back)
      apply Run.no
      · exact decide_eq_false (show ¬j ≥ s.regs R.i by rw [h.index]; exact Nat.not_le.mpr dir.1)
      apply Run.store
      apply Run.jump (l := .next)
      change Run B.next (store (setReg s R.k j) (s.regs R.j + 2) (s.regs R.i - j)) _ _
      rw [h.index, ← dir.2]
      exact .refl
    · rename_i forward
      apply Run.no
      · exact decide_eq_false (show s.mem (s.regs R.j + 1) ≠ 1 by rw [sign]; exact forward)
      apply Run.no
      · exact decide_eq_false (show ¬j < s.regs R.i by rw [h.index]; exact Nat.not_lt.mpr dir.1)
      apply Run.store
      apply Run.jump (l := .next)
      change Run B.next (store (setReg s R.k j) (s.regs R.j + 2) (j - s.regs R.i)) _ _
      rw [h.index, ← dir.2]
      exact .refl
  · simp [At_cons, op, sign, unused]

private theorem plain (h : Ready p i s) (mem : At s.mem (s.regs R.j) xs)
    (shape : ∃ op tail, xs = op :: tail ∧ op ≠ 6 ∧ op ≠ 7) :
    ∃ t, Run B.branch s B.next t ∧ Effect s t xs := by
  obtain ⟨op, tail, rfl, notCond, notJump⟩ := shape
  have tag := (At_cons.mp mem).1
  refine ⟨s, ?_, mem, fun _ _ => rfl, fun _ _ => rfl⟩
  apply Run.no
  · exact decide_eq_false h.active
  apply Run.no
  · exact decide_eq_false (show s.mem (s.regs R.j) ≠ 6 by rw [tag]; exact notCond)
  apply Run.yes (l := .next)
  · exact decide_eq_true (show s.mem (s.regs R.j) ≠ 7 by rw [tag]; exact notJump)
  exact .refl

/-- The *same* row determines the absolute fields in memory and the
reference `compactRow`. No extra direction or boundary premise is needed. -/
theorem branch {r : Row} (h : Ready p i s)
    (mem : At s.mem (s.regs R.j) (pendingRow (oldPC p i) r))
    (hit : compactRow p i r = some xs) :
    ∃ t, Run B.branch s B.next t ∧ Effect s t xs := by
  cases r with
  | vector v =>
    cases hit
    apply plain h mem
    cases v with
    | bin op => cases op <;> exact ⟨_, _, rfl, by decide, by decide⟩
    | _ => exact ⟨_, _, rfl, by decide, by decide⟩
  | scalar ins =>
    cases ins with
    | basic b =>
      cases b <;> cases hit <;> apply plain h mem <;> exact ⟨_, _, rfl, by decide, by decide⟩
    | bz d off =>
      simp only [compactRow] at hit
      split at hit
      · contradiction
      obtain ⟨q, edge, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact conditional h mem (forward_iff.mp edge).2
    | jmp off =>
      simp only [pendingRow] at mem
      simp only [compactRow] at hit
      obtain ⟨q, edge, rfl⟩ := Option.map_eq_some_iff.mp hit
      by_cases back : (Isa.encInt off).1 = 1
      · simp only [back, ↓reduceIte, beq_self_eq_true] at mem edge ⊢
        obtain ⟨_, _, pos, le, dst⟩ := backward_iff.mp edge
        exact jump h mem dst (by simp only [↓reduceIte]; omega)
      · simp only [back, ↓reduceIte, beq_eq_false_iff_ne.mpr back] at mem edge
        exact jump h mem (forward_iff.mp edge).2 (by rw [ite_eq_right back]; omega)

end FormLang.Stage2.SimdGuest.FinishPass
