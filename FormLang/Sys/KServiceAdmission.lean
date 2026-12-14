import FormLang.Sys.KServiceSession

/-!
# Finite intake windows for wire sessions

Reserve one global and one tenant slot *before* decoding each frame. Stop at
first exhaustion without scanning past a blocked owner. This is backpressure,
not fairness. The caller supplies authenticated owners, retains the remaining
credits and decides when to replenish. No clock or physical queue is modeled.
-/
namespace FormLang.Sys.KServiceAdmission
open KServiceSession

structure Credits where
  slots : Nat
  tenant : Nat → Nat

def reserve (c : Credits) (i : Nat) : Option Credits :=
  if c.slots = 0 ∨ c.tenant i = 0 then none
  else some ⟨c.slots - 1, fun j => if j = i then c.tenant j - 1 else c.tenant j⟩

structure Window where
  admitted : List Frame
  pending : List Frame
  left : Credits

def intake (c : Credits) : List Frame → Window
  | [] => ⟨[], [], c⟩
  | f :: fs => match reserve c f.owner with
    | none => ⟨[], f :: fs, c⟩
    | some d =>
      let w := intake d fs
      { w with admitted := f :: w.admitted }

def count (i : Nat) (fs : List Frame) := (fs.filter fun f => i == f.owner).length

theorem accounting (c : Credits) (fs : List Frame) :
    let w := intake c fs
    w.admitted ++ w.pending = fs ∧
    w.left.slots + w.admitted.length = c.slots ∧
    (∀ i, w.left.tenant i + count i w.admitted = c.tenant i) ∧
    (∀ f tail, w.pending = f :: tail → reserve w.left f.owner = none) := by
  induction fs generalizing c with
  | nil => simp [intake, count]
  | cons f fs ih =>
    cases e : reserve c f.owner with
    | none => simp [intake, e, count]
    | some d =>
      obtain ⟨partition, total, localEq, blocked⟩ := ih d
      simp only [intake, e, List.cons_append, List.length_cons]
      refine ⟨congrArg (List.cons f) partition, ?_, ?_, blocked⟩
      · unfold reserve at e
        split at e
        · contradiction
        next h => cases e; simp only at total; omega
      · intro i
        specialize localEq i
        unfold reserve at e
        split at e
        · contradiction
        next h =>
          cases e
          by_cases hi : i = f.owner
          · subst i; simp [count] at localEq ⊢; omega
          · simpa [count, hi] using localEq

/-- Resuming the pending suffix with the same credits cannot grant extra work. -/
theorem stopped (c : Credits) (fs : List Frame) :
    let w := intake c fs
    intake w.left w.pending = ⟨[], w.pending, w.left⟩ := by
  dsimp only
  cases h : (intake c fs).pending with
  | nil => rfl
  | cons f tail => simp [intake, (accounting c fs).2.2.2 f tail h]

/-- Chunk boundaries cannot reset a budget or bypass a blocked request. -/
theorem append (c : Credits) (xs ys : List Frame) :
    let w := intake c xs
    intake c (xs ++ ys) = match w.pending with
      | [] =>
        let next := intake w.left ys
        { next with admitted := w.admitted ++ next.admitted }
      | f :: fs => { w with pending := f :: (fs ++ ys) } := by
  induction xs generalizing c with
  | nil => simp [intake]
  | cons f fs ih =>
    cases e : reserve c f.owner with
    | none => simp [intake, e]
    | some d =>
      simp only [List.cons_append, intake, e, ih d]
      cases (intake d fs).pending <;> rfl

theorem owners {s fs rs t} (run : Run s fs rs t) : rs.map Prod.fst = fs.map Frame.owner := by
  induction run with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

/-- Receipt reconciliation includes malformed, cancelled, rejected and empty jobs. -/
theorem receipts {s c fs rs t} (run : Run s (intake c fs).admitted rs t) (i : Nat) :
    (intake c fs).left.slots + rs.length = c.slots ∧
    (intake c fs).left.tenant i + (view i rs t).1.length = c.tenant i := by
  have eq := owners run
  have len := congrArg List.length eq
  simp only [List.length_map] at len
  have visible := congrArg (fun xs => (xs.filter fun j => i == j).length) eq
  simp only [List.filter_map, List.length_map, Function.comp_def] at visible
  obtain ⟨_, total, per, _⟩ := accounting c fs
  simp only [view, List.length_map, len, visible]
  exact ⟨total, per i⟩

end FormLang.Sys.KServiceAdmission
