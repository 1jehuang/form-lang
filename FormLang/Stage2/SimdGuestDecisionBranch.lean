import FormLang.Stage2.SimdGuestFrame
import FormLang.Stage2.SimdGuestPatchWidth

/-!
# Slot 37: deciding the branch pass on arbitrary RAM

The guest reads each old-PC marker from the memory *after* earlier rows
have been relocated. No separation between the marker map and output, or
validity of the pending rows, is needed for this decision.
-/
namespace FormLang.Stage2.SimdGuest.Decision

namespace Branch

private def displace (m : Nat → Nat) (i j target : Nat) : Option (Nat → Nat) :=
  if m j = 6 then
    if target < i then none else some (Isa.upd m (j + 3) (target - i))
  else if m (j + 1) = 1 then
    if target ≥ i then none else some (Isa.upd m (j + 2) (i - target))
  else
    if target < i then none else some (Isa.upd m (j + 2) (target - i))

private def resolve (m : Nat → Nat) (pc i j k : Nat) : Option (Nat → Nat) :=
  if k = 0 then none
  else if k > pc then none
  else if m (8900000 + k) = 0 then none
  else displace m i j (m (8900000 + k) - 1)

private def row (m : Nat → Nat) (pc i j : Nat) : Option (Nat → Nat) :=
  if m j = 6 then resolve m pc i j (m (j + 3))
  else if m j ≠ 7 then some m
  else resolve m pc i j (m (j + 2))

private def walk (pc : Nat) (m : Nat → Nat) (i j : Nat) : Nat → Option (Nat → Nat)
  | 0 => some m
  | n + 1 => match row m pc i j with
    | none => none
    | some m' => walk pc m' (i + 1) (j + 4) n

variable {s : St} {k : Nat}

/-- A refusal happens before this row's store. A completed row only uses
the temporary `k` and leaves the earlier output untouched. -/
private def RowPath (s : St) : Option (Nat → Nat) → Prop
  | none => ∃ t, Run B.branch s B.halt t ∧ t.mem = s.mem
  | some m => ∃ t, Run B.branch s B.next t ∧ t.mem = m ∧
      (∀ r, r ≠ R.k → t.regs r = s.regs r) ∧ ∀ a < s.regs R.j, m a = s.mem a

private theorem written {offset v : Nat}
    (path : Run B.branch s B.next (store (setReg s R.k k) (s.regs R.j + offset) v)) :
    RowPath s (some (Isa.upd s.mem (s.regs R.j + offset) v)) := by
  refine ⟨_, path, rfl, fun _ ne => ite_eq_right ne, fun a lt => ?_⟩
  exact ite_eq_right (show a ≠ s.regs R.j + offset by omega)

private theorem displacement (head : Run B.branch s (B.resolve.drop 5) (setReg s R.k k)) :
    RowPath s (displace s.mem (s.regs R.i) (s.regs R.j) k) := by
  unfold displace
  split
  · rename_i cond
    have enter : Run B.branch s B.forward (setReg s R.k k) :=
      head.trans (Run.yes (l := .forward) (decide_eq_true cond) .refl)
    split
    · rename_i bad
      exact ⟨_, enter.trans (Run.yes (l := .halt) (decide_eq_true bad) .refl), rfl⟩
    · rename_i ok
      apply written (k := k)
      exact enter.trans (Run.no (decide_eq_false ok) (Run.store (Run.label .refl)))
  rename_i jump
  have sign : Run B.branch s (B.resolve.drop 6) (setReg s R.k k) :=
    head.trans (Run.no (decide_eq_false jump) .refl)
  split
  · rename_i back
    have enter : Run B.branch s B.back (setReg s R.k k) :=
      sign.trans (Run.yes (l := .back) (decide_eq_true back) .refl)
    split
    · rename_i bad
      exact ⟨_, enter.trans (Run.yes (l := .halt) (decide_eq_true bad) .refl), rfl⟩
    · rename_i ok
      apply written (k := k)
      exact enter.trans (Run.no (decide_eq_false ok) (Run.store (Run.jump (l := .next) .refl)))
  · rename_i forward
    have enter : Run B.branch s (B.resolve.drop 7) (setReg s R.k k) :=
      sign.trans (Run.no (decide_eq_false forward) .refl)
    split
    · rename_i bad
      exact ⟨_, enter.trans (Run.yes (l := .halt) (decide_eq_true bad) .refl), rfl⟩
    · rename_i ok
      apply written (k := k)
      exact enter.trans (Run.no (decide_eq_false ok) (Run.store (Run.jump (l := .next) .refl)))

private theorem resolution (head : Run B.branch s B.resolve (setReg s R.k k)) :
    RowPath s (resolve s.mem (s.regs R.pc) (s.regs R.i) (s.regs R.j) k) := by
  unfold resolve
  split
  · rename_i zero
    exact ⟨_, head.trans (Run.yes (l := .halt) (decide_eq_true zero) .refl), rfl⟩
  rename_i nz
  have pos : Run B.branch s (B.resolve.drop 1) (setReg s R.k k) :=
    head.trans (Run.no (decide_eq_false nz) .refl)
  split
  · rename_i large
    exact ⟨_, pos.trans (Run.yes (l := .halt) (decide_eq_true large) .refl), rfl⟩
  rename_i bound
  let marker := s.mem (8900000 + k)
  have read : Run B.branch s (B.resolve.drop 3) (setReg s R.k marker) := by
    refine pos.trans (Run.no (decide_eq_false bound) (Run.assign ?_))
    change Run (B.resolve.drop 3) (setReg (setReg s R.k k) R.k marker) _ _
    rw [Patch.set_twice]
    exact .refl
  split
  · rename_i missing
    exact ⟨_, read.trans (Run.yes (l := .halt) (decide_eq_true missing) .refl), rfl⟩
  rename_i hit
  apply displacement
  refine read.trans (Run.no (decide_eq_false hit) (Run.assign ?_))
  change Run (B.resolve.drop 5) (setReg (setReg s R.k marker) R.k (marker - 1)) _ _
  rw [Patch.set_twice]
  exact .refl

private theorem row_path (active : s.regs R.j ≠ s.regs R.out) :
    RowPath s (row s.mem (s.regs R.pc) (s.regs R.i) (s.regs R.j)) := by
  unfold row
  split
  · rename_i cond
    apply resolution
    refine Run.no (decide_eq_false active) ?_
    refine Run.yes (l := .conditional) (decide_eq_true cond) ?_
    exact Run.assign (Run.label .refl)
  rename_i other
  have head : Run B.branch s (B.branch.drop 2) s :=
    Run.no (decide_eq_false active) (Run.no (decide_eq_false other) .refl)
  split
  · rename_i plain
    exact ⟨s, head.trans (Run.yes (l := .next) (decide_eq_true plain) .refl), rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩
  · rename_i jump
    apply resolution
    exact head.trans (Run.no (decide_eq_false jump) (Run.assign (Run.jump (l := .resolve) .refl)))

/-- The distance to `out` counts down in four-word steps. Even a refusal
after multiple stores preserves all memory below the initial cursor. -/
private theorem walk_path (n : Nat) (out : s.regs R.j + 4 * n = s.regs R.out) :
    match walk (s.regs R.pc) s.mem (s.regs R.i) (s.regs R.j) n with
    | none => ∃ t, Run B.branch s B.halt t ∧ ∀ a < s.regs R.j, t.mem a = s.mem a
    | some m => ∃ t, Run B.branch s B.payload t ∧ t.mem = m ∧
        t.regs R.body = s.regs R.body ∧ t.regs R.end = s.regs R.end ∧
        t.regs R.out = s.regs R.out ∧ ∀ a < s.regs R.j, m a = s.mem a := by
  induction n generalizing s with
  | zero =>
    rw [walk]
    exact ⟨s, Run.yes (l := .payload) (decide_eq_true out) .refl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl⟩
  | succ n ih =>
    have step := row_path (s := s) (by omega)
    rw [walk]
    cases first : row s.mem (s.regs R.pc) (s.regs R.i) (s.regs R.j) with
    | none =>
      rw [first] at step
      obtain ⟨t, path, mem⟩ := step
      exact ⟨t, path, fun a _ => congrFun mem a⟩
    | some m =>
      rw [first] at step
      dsimp only
      obtain ⟨t, path, rfl, reg, frame⟩ := step
      let u := setReg (setReg t R.i (t.regs R.i + 1)) R.j (t.regs R.j + 4)
      have head : Run B.branch s B.branch u :=
        path.trans (Run.assign (Run.assign (Run.jump (l := .branch) .refl)))
      have i : u.regs R.i = s.regs R.i + 1 := congrArg (· + 1) (reg R.i (by decide))
      have j : u.regs R.j = s.regs R.j + 4 := congrArg (· + 4) (reg R.j (by decide))
      have pc : u.regs R.pc = s.regs R.pc := reg R.pc (by decide)
      have stop : u.regs R.out = s.regs R.out := reg R.out (by decide)
      have more := ih (s := u) (by rw [j, stop]; omega)
      rw [pc, show u.mem = t.mem from rfl, i, j] at more
      cases last : walk (s.regs R.pc) t.mem (s.regs R.i + 1) (s.regs R.j + 4) n with
      | none =>
        rw [last] at more
        obtain ⟨v, tail, same⟩ := more
        exact ⟨v, head.trans tail, fun a lt => (same a (by omega)).trans (frame a lt)⟩
      | some m =>
        rw [last] at more
        obtain ⟨v, tail, mem, body, fin, limit, same⟩ := more
        exact ⟨v, head.trans tail, mem, body.trans (reg R.body (by decide)),
          fin.trans (reg R.end (by decide)), limit.trans stop,
          fun a lt => (same a (by omega)).trans (frame a lt)⟩

end Branch

/-- Relocate exactly `rows` output records in place, or refuse at the first
invalid absolute target, marker, or displacement direction. -/
def branchCheck (m : Nat → Nat) (pc rows : Nat) : Option (Nat → Nat) :=
  Branch.walk pc m 0 9000000 rows

/-- Exact branch continuation or refusal for every initial RAM and PC. -/
theorem branch_path (s : St) (i : s.regs R.i = 0) (j : s.regs R.j = 9000000)
    (out : s.regs R.out = 9000000 + 4 * s.regs R.row) :
    match branchCheck s.mem (s.regs R.pc) (s.regs R.row) with
    | none => ∃ t, Run B.branch s B.halt t ∧ ∀ a < 9000000, t.mem a = s.mem a
    | some m => ∃ t, Run B.branch s B.payload t ∧ t.mem = m ∧
        t.regs R.body = s.regs R.body ∧ t.regs R.end = s.regs R.end ∧
        t.regs R.out = s.regs R.out ∧ ∀ a < 9000000, m a = s.mem a := by
  have path := Branch.walk_path (s := s) (s.regs R.row) (by rw [j, out])
  rw [i, j] at path
  exact path

end FormLang.Stage2.SimdGuest.Decision
