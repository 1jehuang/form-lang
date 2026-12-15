import Init

/-!
The goal-stack algorithm of `bootstrap/logic.form`, on the relocated word
frames of `bootstrap/logic_source.form`. `check` compares **addresses**, not
syntax. `Represents` relates those addresses to syntax and checks the
specialization rows. `verify` checks a finite witness for that relation.
Neither the source parser, RAM layout nor execution of the guest is proved
here. In particular the published frame has erased atom names and binder
bodies. A raw verdict alone cannot identify a source statement.
-/
namespace FormLang.Stage2.LogicCheck

/-! ## Syntax and semantics -/

/-- Only one binder can be active. An indexed occurrence in its body denotes
that binder, independently of its spelling (private placeholder zero). -/
inductive Body where
  | atom (name : Nat)
  | pred (name : Nat)
  | imp (left right : Body)
  | conj (left right : Body)
  deriving DecidableEq

inductive Formula where
  | atom (name : Nat)
  | indexed (name index : Nat)
  | imp (left right : Formula)
  | conj (left right : Formula)
  | all (body : Body)
  deriving DecidableEq

def Body.specialize (i : Nat) : Body → Formula
  | .atom p => .atom p
  | .pred p => .indexed p i
  | .imp a b => .imp (a.specialize i) (b.specialize i)
  | .conj a b => .conj (a.specialize i) (b.specialize i)

/-- `level = 0` means closed. Not even a stray placeholder counts as closed. -/
def Formula.level : Formula → Nat
  | .atom _ | .all _ => 0
  | .indexed _ i => max 1 i
  | .imp a b | .conj a b => max a.level b.level

universe u

structure Interpretation (ι : Type u) where
  atom : Nat → Prop
  pred : Nat → ι → Prop

variable {ι : Type u}

/-- Missing indices need no default inhabitant of `ι`. -/
abbrev Env (ι : Type u) := Nat → Option ι

def Body.holds (M : Interpretation ι) (x : ι) : Body → Prop
  | .atom p => M.atom p
  | .pred p => M.pred p x
  | .imp a b => a.holds M x → b.holds M x
  | .conj a b => a.holds M x ∧ b.holds M x

def Formula.holds (M : Interpretation ι) (ρ : Env ι) : Formula → Prop
  | .atom p => M.atom p
  | .indexed p i => match ρ i with
    | some x => M.pred p x
    | none => False
  | .imp a b => a.holds M ρ → b.holds M ρ
  | .conj a b => a.holds M ρ ∧ b.holds M ρ
  | .all a => ∀ x, a.holds M x

/-! ## Relocated frame and stack machine -/

abbrev Frame := List Nat
abbrev Triple := Nat × Nat × Nat

def base := 524288

def word (w : Frame) (p : Nat) : Option Nat :=
  if base ≤ p then w[p - base]? else none

def triple (w : Frame) (p : Nat) : Option Triple := do
  return (← word w p, ← word w (p+1), ← word w (p+2))

inductive Tactic where
  | intro | split | exact (h : Nat) | apply (h : Nat) | cases (h : Nat)
  | mp (h k : Nat) | generalize (i : Nat) | atIndex (h i : Nat)

def decode : Triple → Option Tactic
  | (0,_,_) => some .intro
  | (1,_,_) => some .split
  | (2,h,_) => some (.exact h)
  | (3,h,_) => some (.apply h)
  | (4,h,_) => some (.cases h)
  | (5,h,k) => some (.mp h k)
  | (6,_,i) => some (.generalize i)
  | (7,h,i) => some (.atIndex h i)
  | _ => none

/-- The source has already numbered indices. Decode exactly the declared
number of triples, leaving the rest of the frame for the DAG and tables. -/
def script (w : Frame) : Option (List Tactic) := do
  let n ← w[0]?
  guard (n ≤ 8192)
  (List.range n).mapM fun j => (triple w (base + 2 + 3*j)).bind decode

/-- Active prefix of the shared 1-based context, and the list obtained by
following this goal's index-parent links. Neither includes a sibling's work. -/
structure Goal where
  target : Nat
  ctx : List Nat
  scope : List Nat

def hyp (ctx : List Nat) : Nat → Option Nat
  | 0 => none
  | h+1 => ctx[h]?

def instanceAt (w : Frame) (p i : Nat) : Option Nat :=
  match triple w p with
  | some (3,t,n) => if 0 < i ∧ i ≤ n then word w (t + (i-1)) else none
  | _ => none

/-- One checked transition. `used` is global, even across pending goals.
The stack top is on the left. Reject rather than using sentinel addresses. -/
def step (w : Frame) (used : Nat) (g : Goal) (rest : List Goal) :
    Tactic → Option (Nat × List Goal)
  | .intro =>
    match triple w g.target with
    | some (1,a,b) => some (used, ⟨b, g.ctx ++ [a], g.scope⟩ :: rest)
    | _ => none
  | .split =>
    match triple w g.target with
    | some (2,a,b) => some (used, {g with target := a} :: {g with target := b} :: rest)
    | _ => none
  | .exact h => if hyp g.ctx h = some g.target then some (used, rest) else none
  | .apply h => do
    let p ← hyp g.ctx h
    match triple w p with
    | some (1,a,b) =>
      if b = g.target then some (used, {g with target := a} :: rest) else none
    | _ => none
  | .cases h => do
    let p ← hyp g.ctx h
    match triple w p with
    | some (2,a,b) => some (used, {g with ctx := g.ctx ++ [a,b]} :: rest)
    | _ => none
  | .mp h k => do
    let p ← hyp g.ctx h
    match triple w p with
    | some (1,a,b) =>
      if hyp g.ctx k = some a then some (used, {g with ctx := g.ctx ++ [b]} :: rest)
      else none
    | _ => none
  | .generalize i => do
    let q ← instanceAt w g.target i
    if i = used + 1 then some (i, ⟨q, g.ctx, i :: g.scope⟩ :: rest) else none
  | .atIndex h i => do
    let p ← hyp g.ctx h
    let q ← instanceAt w p i
    if i ∈ g.scope then some (used, {g with ctx := g.ctx ++ [q]} :: rest) else none

def run (w : Frame) : List Tactic → Nat → List Goal → Bool
  | [], _, gs => gs.isEmpty
  | _ :: _, _, [] => false
  | t :: ts, used, g :: gs =>
    match step w used g gs t with
    | none => false
    | some (n, next) => run w ts n next

def check (w : Frame) : Bool :=
  match w[1]?, script w with
  | some p, some ts => run w ts 0 [⟨p, [], []⟩]
  | _, _ => false

/-! ## Syntactic correspondence

One label per address suffices. There is no need to assume optimal sharing,
the converse of pointer identity, or any truth of a formula. For universals
the correspondence checks every published instance against substitution,
not merely that the referenced address exists. Empty rows are allowed.
-/

abbrev Labels := Nat → Option Formula

def nodeOK (w : Frame) (L : Labels) (p : Nat) (f : Formula) : Bool :=
  match triple w p, f with
  | some (0,0,0), .atom _ => true
  | some (1,a,b), .imp x y | some (2,a,b), .conj x y =>
    decide (L a = some x ∧ L b = some y)
  | some (3,t,n), .all body =>
    (List.range n).all fun j => decide ((word w (t+j)).bind L = some (body.specialize (j+1)))
  | some (4,a,i), .indexed name j => decide (i = j ∧ L a = some (.atom name))
  | _, _ => false

def Represents (w : Frame) (L : Labels) : Prop :=
  ∀ ⦃p f⦄, L p = some f → nodeOK w L p f = true

abbrev Certificate := List (Nat × Formula)

def labels (c : Certificate) : Labels := fun p => c.lookup p

/-- A checkable witness *outside* the native algorithm. The certificate may
omit unreachable nodes, including erased private binder templates. -/
def verify (w : Frame) (c : Certificate) (f : Formula) : Bool :=
  decide (f.level = 0 ∧ w[1]?.bind (labels c) = some f) &&
  c.all (fun (p,x) => nodeOK w (labels c) p x) && check w

variable {w : Frame} {L : Labels} {f : Formula} {p q a b i n : Nat}

private theorem Represents.imp (R : Represents w L) (lab : L p = some f)
    (read : triple w p = some (1,a,b)) :
    ∃ x y, f = .imp x y ∧ L a = some x ∧ L b = some y := by
  have ok := R lab
  cases f <;> simp [nodeOK, read] at ok
  exact ⟨_, _, rfl, ok⟩

private theorem Represents.conj (R : Represents w L) (lab : L p = some f)
    (read : triple w p = some (2,a,b)) :
    ∃ x y, f = .conj x y ∧ L a = some x ∧ L b = some y := by
  have ok := R lab
  cases f <;> simp [nodeOK, read] at ok
  exact ⟨_, _, rfl, ok⟩

theorem Represents.specialize (R : Represents w L) (lab : L p = some f)
    (hit : instanceAt w p i = some q) :
    ∃ body, f = .all body ∧ L q = some (body.specialize i) := by
  unfold instanceAt at hit
  split at hit <;> try contradiction
  rename_i t size read
  split at hit <;> try contradiction
  rename_i bounds
  have ok := R lab
  cases f <;> simp only [nodeOK, read, Bool.false_eq_true] at ok
  all_goals try contradiction
  refine ⟨_, rfl, ?_⟩
  have entry := List.all_eq_true.mp ok (i-1) (List.mem_range.mpr (by omega))
  simpa [hit, Nat.sub_add_cancel bounds.1] using entry

/-! ## Fresh indices -/

private def extend (ρ : Env ι) (n : Nat) (x : ι) : Env ι :=
  fun i => if i = n+1 then some x else ρ i

variable {M : Interpretation ι} {ρ : Env ι} {x : ι}

private theorem Body.level_specialize (body : Body) (pos : 0 < i) :
    (body.specialize i).level ≤ i := by
  induction body with
  | atom => exact Nat.zero_le _
  | pred => exact Nat.max_le.mpr ⟨pos, Nat.le_refl _⟩
  | imp _ _ ha hb | conj _ _ ha hb => exact Nat.max_le.mpr ⟨ha,hb⟩

theorem Body.holds_specialize (body : Body) (M : Interpretation ι) (val : ρ i = some x) :
    (body.specialize i).holds M ρ ↔ body.holds M x := by
  induction body <;> simp_all [specialize, Formula.holds, holds]

/-- Extending the environment cannot change an older assumption. -/
private theorem Formula.fresh (M : Interpretation ι) (ρ : Env ι) (x : ι) (bound : f.level ≤ n) :
    f.holds M (extend ρ n x) ↔ f.holds M ρ := by
  induction f with
  | atom | all => rfl
  | indexed p i =>
    have hi : i ≤ n := (Nat.max_le.mp bound).2
    simp [holds, extend, show i ≠ n+1 by omega]
  | imp _ _ ha hb | conj _ _ ha hb =>
    obtain ⟨left,right⟩ := Nat.max_le.mp bound
    simp only [holds, ha left, hb right]

private theorem hyp_mem {ctx : List Nat} (hit : hyp ctx i = some p) : p ∈ ctx := by
  cases i with
  | zero => contradiction
  | succ i => exact List.mem_of_getElem? (i := i) hit

end FormLang.Stage2.LogicCheck
