import FormLang.Architecture.Core

/-! Bounded falsification before attempting the invariant proofs of `Spec`.
Each edge records its target so even nondeterministic labels replay unambiguously. -/
namespace FormLang.Architecture.Counterexample

variable {S A : Type} (next : S → List (A × S)) (bad : S → Bool)

/-- Every edge is available at its source and the final state violates the check. -/
inductive Replay : S → List (A × S) → Prop where
  | stop {s} : bad s = true → Replay s []
  | step {s e es} : e ∈ next s → Replay e.2 es → Replay s (e :: es)

/-- Search one depth, breaking ties in successor order. -/
def atDepth : Nat → S → Option (List (A × S))
  | 0, s => if bad s then some [] else none
  | n+1, s => (next s).findSome? fun e => (atDepth n e.2).map (e :: ·)

/-- Iterative deepening includes the start, even with no fuel or successors. -/
def search : Nat → S → Option (List (A × S))
  | 0, s => atDepth next bad 0 s
  | n+1, s => (search n s).orElse fun _ => atDepth next bad (n+1) s

variable {next bad} {s : S} {n : Nat} {es : List (A × S)}

private theorem found {X Y : Type} {f : X → Option Y} {xs : List X} {y : Y}
    (h : xs.findSome? f = some y) : ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.findSome?_cons] at h
    cases hx : f x with
    | none =>
      rw [hx] at h
      obtain ⟨a, ha, eq⟩ := ih h
      exact ⟨a, .tail x ha, eq⟩
    | some z => rw [hx] at h; exact ⟨x, .head _, hx.trans h⟩

private theorem missed {X Y : Type} {f : X → Option Y} {xs : List X} {x : X}
    (h : xs.findSome? f = none) (m : x ∈ xs) : f x = none := by
  induction m with
  | head =>
    rw [List.findSome?_cons] at h
    cases hx : f x <;> rw [hx] at h
    contradiction
  | tail a _ ih =>
    rw [List.findSome?_cons] at h
    cases ha : f a <;> rw [ha] at h
    · exact ih h
    · contradiction

private theorem depth_sound (h : atDepth next bad n s = some es) :
    Replay next bad s es ∧ es.length = n := by
  induction n generalizing s es with
  | zero =>
    rw [atDepth] at h
    split at h
    · cases h; exact ⟨.stop ‹_›, rfl⟩
    · contradiction
  | succ n ih =>
    rw [atDepth] at h
    obtain ⟨e, m, hit⟩ := found h
    change (atDepth next bad n e.2).map (e :: ·) = some es at hit
    cases eq : atDepth next bad n e.2 <;> rw [eq] at hit
    · contradiction
    · cases hit
      obtain ⟨r, len⟩ := ih eq
      exact ⟨.step m r, congrArg Nat.succ len⟩

private theorem depth_complete (r : Replay next bad s es) :
    atDepth next bad es.length s ≠ none := by
  induction r with
  | stop hb =>
    intro h
    rw [List.length_nil, atDepth, ite_eq_left hb] at h
    contradiction
  | @step s e es m _ ih =>
    intro h
    rw [List.length_cons, atDepth] at h
    have miss := missed h m
    change (atDepth next bad es.length e.2).map (e :: ·) = none at miss
    cases eq : atDepth next bad es.length e.2 with
    | none => exact ih eq
    | some _ => rw [eq] at miss; contradiction

/-- Failure excludes every violating replay within the inclusive bound. -/
theorem complete (r : Replay next bad s es) (le : es.length ≤ n) :
    search next bad n s ≠ none := by
  induction n with
  | zero =>
    have h := depth_complete r
    rw [Nat.le_zero.mp le] at h
    exact h
  | succ n ih =>
    intro h
    rw [search] at h
    cases eq : search next bad n s <;> rw [eq] at h
    · cases Nat.lt_or_eq_of_le le with
      | inl lt => exact ih (Nat.le_of_lt_succ lt) eq
      | inr len =>
        have hit := depth_complete r
        rw [len] at hit
        exact hit h
    · contradiction

theorem sound (h : search next bad n s = some es) :
    Replay next bad s es ∧ es.length ≤ n := by
  induction n with
  | zero =>
    obtain ⟨r, len⟩ := depth_sound (n := 0) h
    exact ⟨r, Nat.le_of_eq len⟩
  | succ n ih =>
    rw [search] at h
    cases eq : search next bad n s <;> rw [eq] at h
    · obtain ⟨r, len⟩ := depth_sound (n := n+1) h
      exact ⟨r, Nat.le_of_eq len⟩
    · cases h
      obtain ⟨r, le⟩ := ih eq
      exact ⟨r, Nat.le_succ_of_le le⟩

/-- Minimal among all violating traces, not just those in the search tree. -/
theorem shortest (h : search next bad n s = some es) {other : List (A × S)}
    (r : Replay next bad s other) : es.length ≤ other.length := by
  induction n with
  | zero => exact Nat.le_trans (sound h).2 (Nat.zero_le _)
  | succ n ih =>
    have le := (sound h).2
    rw [search] at h
    cases eq : search next bad n s <;> rw [eq] at h
    · exact Nat.le_trans le (Nat.lt_of_not_ge fun small => complete r small eq)
    · cases h; exact ih eq

namespace LostUpdate

/- Two one-shot increments under sequentially consistent interleaving.
The scheduler chooses either unfinished thread at each boundary. -/
inductive Thread where | left | right deriving Repr
inductive Local where | ready | loaded (value : Nat) | done deriving Repr
open Thread Local

structure State where
  count : Nat
  lhs : Local
  rhs : Local
  deriving Repr

def start : State := ⟨0, ready, ready⟩

private def run (atomic : Bool) (count : Nat) : Local → Option (Nat × Local)
  | ready => if atomic then some (count+1, done) else some (count, loaded count)
  | loaded saved => some (saved+1, done)
  | done => none

def steps (atomic : Bool) (s : State) : List (Thread × State) :=
  [left, right].filterMap fun t => match t with
    | left => (run atomic s.count s.lhs).map fun (n, pc) => (left, ⟨n, pc, s.rhs⟩)
    | right => (run atomic s.count s.rhs).map fun (n, pc) => (right, ⟨n, s.lhs, pc⟩)

private def finished : Local → Bool
  | ready => false
  | loaded _ => false
  | done => true

def lost (s : State) : Bool :=
  finished s.lhs && finished s.rhs && !(Nat.beq s.count 2)

def race : List (Thread × State) :=
  [(left, ⟨0, loaded 0, ready⟩), (right, ⟨0, loaded 0, loaded 0⟩),
   (left, ⟨1, done, loaded 0⟩), (right, ⟨1, done, done⟩)]

theorem found_race : search (steps false) lost 4 start = some race := rfl
theorem replay_race : Replay (steps false) lost start race := (sound found_race).1
theorem too_shallow : search (steps false) lost 3 start = none := rfl
theorem atomic_control : search (steps true) lost 4 start = none := rfl
theorem bad_start : search (steps true) lost 0 ⟨1, done, done⟩ = some [] := rfl

end LostUpdate
end FormLang.Architecture.Counterexample
