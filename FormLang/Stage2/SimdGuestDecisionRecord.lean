import FormLang.Stage2.SimdGuestDecisionFinish
import FormLang.Stage2.SimdGuestDecisionScalar
import FormLang.Stage2.SimdGuestDecisionVector

/-!
# Decide all remaining rows of the physical packet

Recurse on the unconsumed ISA cells, not a speculative instruction budget.
Widths come from the paired table entries (scalar) or the decoded plan
(vector). The table is checked once more at the terminal old PC, before
any of the final shape, branch or word checks.
-/
namespace FormLang.Stage2.SimdGuest.Decision

def scalarPiece (l : Layout) (u : Walk) (q : Quad) : Except Failure Piece :=
  match scalarCheck u.mem u.pc l.table u.rv l.stop q.op q.d q.a q.b with
  | none => .error .scalar
  | some (w, a, b) => .ok ⟨u.mem, 0, w, 0, ⟨q.op, q.d, a, b⟩⟩

def rowCheck (l : Layout) (u : Walk) : Except Failure Piece :=
  let q := fetch u.mem u.src
  if q.op = 5 then vectorCheck l u else scalarPiece l u q

def records (l : Layout) (u : Walk) : Verdict :=
  if u.mark.mem (l.table + u.pc) ≠ 5248000 + u.rv - l.body then .refused .relocation else
  if u.src = l.body then finishCheck l u.mark else
  if u.rv ≥ l.stop then .refused .exhausted else
  if u.src + 4 > l.body then .refused .partialRow else
  match rowCheck l u.mark with
  | .error why => .refused why
  | .ok part => records l (u.mark.resume part)
termination_by l.body - u.src
decreasing_by simp only [Walk.resume, Walk.mark]; omega

variable {l : Layout} {u : Walk} {s : St}

private theorem scalar_piece_path {q : Quad} (h : Live l u) (f : Matches l u s)
    (values : Holds q s) (space : u.src + 4 ≤ l.body) :
    PiecePath B.scalar s l u (scalarPiece l u q) := by
  have path := scalar_path s
  rw [f.mem, f.pc, f.table, f.rv, f.stop, values.op, values.d, values.a, values.b] at path
  unfold scalarPiece
  cases hit : scalarCheck u.mem u.pc l.table u.rv l.stop q.op q.d q.a q.b with
  | none =>
    rw [hit] at path
    obtain ⟨t, run, eq⟩ := path
    exact ⟨t, run, show Clear t.mem by rw [eq]; exact h.status⟩
  | some val =>
    obtain ⟨w, a, b⟩ := val
    rw [hit] at path
    obtain ⟨_, _, t, run, mem, rv, av, bv, keep⟩ := path
    refine ⟨t, run, ⟨?_, ?_, ?_, ?_, ?_⟩, mem, ?_, ?_, ?_, rv, ?_, ?_, ⟨?_, ?_, av, bv⟩,
      space, h.tables, h.status⟩
    all_goals rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    · exact f.image
    · exact f.body
    · exact f.stop
    · exact f.table
    · exact f.groups
    · exact f.plan
    · exact f.src
    · exact f.pc
    · exact f.row
    · exact f.out
    · exact values.op
    · exact values.d

private theorem read_path (h : Live l u) (f : Matches l u s) (live : u.rv < l.stop)
    (space : u.src + 4 ≤ l.body) : PiecePath B.read s l u (rowCheck l u) := by
  have before : s.regs R.rv < s.regs R.end := by rw [f.rv, f.stop]; exact live
  have room : s.regs R.src + 4 ≤ s.regs R.body := by rw [f.src, f.body]; exact space
  have path := Record.load_run before room
  rw [f.fetched.op] at path
  apply PiecePath.pre path
  unfold rowCheck
  dsimp only
  split
  · exact vector_path h f.load
  · exact scalar_piece_path h f.load f.fetched space

private theorem marked_clear (h : Live l u) (f : Matches l u s) : Clear (Record.mark s).mem := by
  rw [f.mark.mem]; exact h.mark.status

/-- Covers any prefix actually reached. No hypothesis on subsequent rows,
remaining room, code-word bounds, final status or target admissibility. -/
theorem records_path {l : Layout} {u : Walk} {s : St} (h : Live l u) (f : Matches l u s) :
    Completes B.record s (records l u) := by
  rw [records]
  split
  · rename_i bad
    have mismatch : (Record.mark s).mem (s.regs R.table + s.regs R.pc) ≠
        5248000 + s.regs R.rv - s.regs R.body := by
      rw [f.mark.mem, f.table, f.pc, f.rv, f.body]; exact bad
    exact ⟨Record.mark s, .store (.yes (l := .halt) (decide_eq_true mismatch) .refl), marked_clear h f⟩
  rename_i ok
  have entry := Record.mark_run (s := s) (by
    rw [f.mark.mem, f.table, f.pc, f.rv, f.body]; exact Decidable.of_not_not ok)
  rw [f.src, f.body] at entry
  apply Completes.pre entry
  split
  · exact finish_path h.mark f.mark
  split
  · rename_i full
    have bad : s.regs R.rv ≥ s.regs R.end := by rw [f.rv, f.stop]; exact full
    exact ⟨_, .yes (l := .halt) (decide_eq_true bad) .refl, marked_clear h f⟩
  rename_i live
  split
  · rename_i short
    have miss : ¬s.regs R.rv ≥ s.regs R.end := by rw [f.rv, f.stop]; exact live
    have bad : s.regs R.src + 4 > s.regs R.body := by rw [f.src, f.body]; exact short
    exact ⟨_, .no (decide_eq_false miss) (.yes (l := .halt) (decide_eq_true bad) .refl),
      marked_clear h f⟩
  rename_i room
  have row := read_path h.mark f.mark (Nat.lt_of_not_le live) (Nat.le_of_not_lt room)
  cases result : rowCheck l u.mark with
  | error => rw [result] at row; exact row
  | ok part =>
    rw [result] at row
    obtain ⟨t, path, ready⟩ := row
    exact Completes.pre (path.trans (Record.emit_run t))
      (records_path (ready.live h.mark) ready.emit)
termination_by l.body - u.src
decreasing_by simp only [Walk.resume, Walk.mark]; omega

/-- A total decision on slot 37's input RAM, including unrestricted
counts. The existing legal-input model is not invoked by this algorithm. -/
def check (m : Memory) : Verdict :=
  match header m with
  | some why => .refused why
  | none => records (layout m) (start m)

theorem check_path (s : St) : Completes B.entry s (check s.mem) := by
  unfold check
  cases result : header s.mem with
  | some => have path := header_path s; rw [result] at path; exact path
  | none =>
    obtain ⟨t, path, f⟩ := start_path s result
    exact Completes.pre path (records_path (start_live result) f)

end FormLang.Stage2.SimdGuest.Decision
