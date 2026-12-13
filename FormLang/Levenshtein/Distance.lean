import FormLang.Levenshtein.Unary
import FormLang.Surface
import FormLang.Tactics

/-!
# General byte-string edit distance on a rolling-row accelerator

The sole resource is interior DP cell updates, not instructions or elapsed time.
Boundary initialization, storage and control are free. A competitor is any `Prog`
over this device: it can inspect even the inputs in guards, advance a whole row,
or restart at the boundary. It cannot write a guessed answer to the result port.
The port is valid only at the last row. Thus the lower bound is specific to this
fixed grid protocol, not a quadratic lower bound for unrestricted edit distance.
-/
namespace FormLang.Levenshtein
namespace Grid

open MyersUnary (distance)

/-- First cell and remaining cells, in order of successively shorter target suffixes. -/
abbrev Row := Nat × List Nat

/-- Mathematical invariant only. The executable code never calls `distance`. -/
def expected (xs : List UInt8) : List UInt8 → Row
  | [] => (distance xs [], [])
  | y :: ys =>
    let r := expected xs ys
    (distance xs (y :: ys), r.1 :: r.2)

theorem first (xs ys : List UInt8) : (expected xs ys).1 = distance xs ys := by
  cases ys <;> rfl

def boundary (n : Nat) : Row := (n, (List.range n).reverse)

theorem boundary_ok (ys : List UInt8) : boundary ys.length = expected [] ys := by
  induction ys with
  | nil => simp [boundary, expected, distance]
  | cons y ys ih =>
    rw [expected, ← ih]
    simp [boundary, distance, List.range_succ]

/-- Consume the previous row from the left. On return from the recursive call,
the new right neighbor, old cell and old diagonal are all available. The final
clause covers a malformed (too short) row, excluded by `advance_ok`. -/
def advance (x : UInt8) : List UInt8 → Row → Row
  | [], (d, _) => (d + 1, [])
  | y :: ys, (up, diag :: ds) =>
    let right := advance x ys (diag, ds)
    (min (1 + up) (min (1 + right.1) ((if x = y then 0 else 1) + diag)), right.1 :: right.2)
  | _ :: _, (_, []) => (0, [])

theorem advance_ok (x : UInt8) (xs ys : List UInt8) :
    advance x ys (expected xs ys) = expected (x :: xs) ys := by
  induction ys with
  | nil => cases xs <;> simp [advance, expected, distance]
  | cons y ys ih =>
    rw [expected, advance, ih]
    conv => rhs; rw [expected]
    simp only [first, distance]

/-- `pending` is stored in reverse so that the next row prepends one source byte. -/
structure State (m n : Nat) where
  pending : List UInt8
  done : List UInt8
  target : List UInt8
  row : Row
  shape : pending.length + done.length = m
  width : target.length = n
  valid : row = expected done target

variable {m n : Nat}

def initial (xs ys : List UInt8) : State xs.length ys.length :=
  ⟨xs.reverse, [], ys, boundary ys.length, by simp, rfl, boundary_ok ys⟩

def source (s : State m n) := s.pending.reverse ++ s.done

def result (s : State m n) : Option Nat := if s.pending.isEmpty then some s.row.1 else none

def spec (s t : State m n) : Prop := result t = some (distance (source s) s.target)

inductive Op where | next | restart

def next : State m n → State m n
  | ⟨[], xs, ys, row, h, w, v⟩ => ⟨[], xs, ys, row, h, w, v⟩
  | ⟨x :: pending, xs, ys, row, h, w, v⟩ =>
    ⟨pending, x :: xs, ys, advance x ys row,
      by simp only [List.length_cons] at *; omega, w, by rw [v, advance_ok]⟩

def restart (s : State m n) : State m n :=
  ⟨(source s).reverse, [], s.target, boundary s.target.length,
    by simpa [source, Nat.add_comm] using s.shape, s.width, boundary_ok s.target⟩

def cells (k : Nat) : Cost Unit := ⟨fun _ => k⟩

def step : Op → State m n → State m n × Cost Unit
  | .next, s => (next s, cells (if s.pending.isEmpty then 0 else n))
  | .restart, s => (restart s, 0)

def remaining (s : State m n) := cells (s.pending.length * n)

theorem progress (s : State m n) :
    source (next s) = source s ∧ (next s).target = s.target ∧
    (next s).pending.length = s.pending.length - 1 ∧
    (step .next s).2 + remaining (next s) = remaining s := by
  rcases s with ⟨_ | ⟨x, ps⟩, xs, ys, row, h, w, v⟩ <;>
    simp [next, source, step, remaining, cells, Nat.succ_mul, Nat.add_comm, Cost.ext_iff, funext_iff]

def rows (k : Nat) : Prog Op (State m n) := .rep k (.op .next)

theorem rows_ok (k : Nat) (s : State m n) (h : s.pending.length ≤ k) :
    spec s (exec step (rows k) s).1 ∧ (exec step (rows k) s).2 = remaining s := by
  induction k generalizing s with
  | zero =>
    change spec s s ∧ 0 = remaining s
    have e : s.pending = [] := by simpa using h
    simp [spec, result, source, e, s.valid, first, remaining, cells]
    rfl
  | succ k ih =>
    obtain ⟨src, tgt, len, work⟩ := progress s
    obtain ⟨ok, cost⟩ := ih (next s) (by omega)
    change spec s (exec step (rows k) (next s)).1 ∧
      (step .next s).2 + (exec step (rows k) (next s)).2 = remaining s
    exact ⟨by simpa only [spec, src, tgt] using ok, by rw [cost, work]⟩

def completed (s : State m n) := s.done.length * n

theorem step_bound (op : Op) (s : State m n) :
    completed (step op s).1 ≤ completed s + (step op s).2.get () := by
  cases op with
  | restart => simp [step, completed, restart]
  | next =>
    rcases s with ⟨_ | ⟨x, ps⟩, xs, ys, row, h, w, v⟩ <;>
      simp [completed, step, next, cells, Nat.succ_mul]

theorem terminal {s t : State m n} (h : spec s t) : completed t = m * n := by
  have empty : t.pending = [] := by
    cases e : t.pending with
    | nil => rfl
    | cons => simp [spec, result, e] at h
  have len : t.done.length = m := by simpa [empty] using t.shape
  rw [completed, len]

end Grid

open Grid

abbrev distanceIface (m n : Nat) : Iface Unit := ⟨Op, State m n, step⟩

variable {m n : Nat}

theorem distance_lower : LowerBound (distanceIface m n) spec remaining := by
  intro Q hQ s r
  change State m n at s
  cases r
  have bound := potential_bound step completed () step_bound Q s
  have endWork : completed (exec step Q s).1 = m * n := terminal (hQ s)
  have total := congrArg (· * n) s.shape
  rw [endWork, ← total, Nat.add_mul] at bound
  rw [Nat.add_comm (completed s)] at bound
  exact Nat.le_of_add_le_add_right bound

/-- Certified on every valid frontier, including a partially completed request. -/
def distanceFn (m n : Nat) : Fn (distanceIface m n) .full where
  body := rows m
  spec := Grid.spec
  costFn := remaining
  lowerBound := remaining
  spec_ok s := (rows_ok m s (Nat.le.intro s.shape)).1
  cost_exact s := (rows_ok m s (Nat.le.intro s.shape)).2
  lb_valid := distance_lower
  certificate := fun _ _ => rfl

/-- Execute the certified program on fresh arbitrary byte strings. -/
def runDistance (xs ys : List UInt8) : Nat :=
  (post (distanceIface xs.length ys.length) (distanceFn xs.length ys.length).body
    (initial xs ys)).row.1

theorem runDistance_eq (xs ys : List UInt8) : runDistance xs ys = MyersUnary.distance xs ys := by
  have h := (distanceFn xs.length ys.length).spec_ok (initial xs ys)
  change Grid.spec (initial xs ys) _ at h
  unfold Grid.spec result at h
  split at h
  · simpa only [runDistance, source, initial, List.reverse_reverse, List.append_nil] using Option.some.inj h
  · contradiction

theorem distance_cost (xs ys : List UInt8) :
    cost (distanceIface xs.length ys.length) (distanceFn xs.length ys.length).body
      (initial xs ys) = cells (xs.length * ys.length) := by
  rw [(distanceFn xs.length ys.length).cost_exact]
  change remaining (initial xs ys) = _
  simp [remaining, initial]

end FormLang.Levenshtein
