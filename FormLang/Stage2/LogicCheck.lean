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
    decide (n ≤ w.length) && (List.range n).all fun j =>
      decide ((word w (t+j)).bind L = some (body.specialize (j+1)))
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
  unfold nodeOK at ok
  rw [read] at ok
  cases f <;> try contradiction
  exact ⟨_, _, rfl, of_decide_eq_true ok⟩

private theorem Represents.conj (R : Represents w L) (lab : L p = some f)
    (read : triple w p = some (2,a,b)) :
    ∃ x y, f = .conj x y ∧ L a = some x ∧ L b = some y := by
  have ok := R lab
  unfold nodeOK at ok
  rw [read] at ok
  cases f <;> try contradiction
  exact ⟨_, _, rfl, of_decide_eq_true ok⟩

theorem Represents.specialize (R : Represents w L) (lab : L p = some f)
    (hit : instanceAt w p i = some q) :
    ∃ body, f = .all body ∧ L q = some (body.specialize i) := by
  unfold instanceAt at hit
  split at hit <;> try contradiction
  rename_i t size read
  split at hit <;> try contradiction
  rename_i bounds
  have ok := R lab
  unfold nodeOK at ok
  rw [read] at ok
  cases f <;> try contradiction
  refine ⟨_, rfl, ?_⟩
  have entries := (Bool.and_eq_true_iff.mp ok).2
  have entry := List.all_eq_true.mp entries (i-1) (List.mem_range.mpr (by omega))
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

/-! ## Backwards invariant

Each pending goal is a sequent, quantified over its own environments. Its
assumptions and conclusion must be labeled and use only indices up to the
global counter. A scoped index also needs an actual value. Quantifying over
these premises lets a step push the bounds forward and pull truth back.
-/

private def Available (ρ : Env ι) (n : Nat) (scope : List Nat) : Prop :=
  ∀ i ∈ scope, 0 < i ∧ i ≤ n ∧ ∃ x, ρ i = some x

private def Fact (L : Labels) (M : Interpretation ι) (ρ : Env ι) (n p : Nat) : Prop :=
  ∃ f, L p = some f ∧ f.level ≤ n ∧ f.holds M ρ

private def Facts (L : Labels) (M : Interpretation ι) (ρ : Env ι) (n : Nat) (ctx : List Nat) : Prop :=
  ∀ p ∈ ctx, Fact L M ρ n p

private def Entails (L : Labels) (M : Interpretation ι) (n : Nat) (g : Goal) : Prop :=
  ∀ ρ, Available ρ n g.scope → Facts L M ρ n g.ctx →
    ∀ f, L g.target = some f → f.level ≤ n → f.holds M ρ

private def Solved (L : Labels) (M : Interpretation ι) (n : Nat) : List Goal → Prop
  | [] => True
  | g :: gs => Entails L M n g ∧ Solved L M n gs

variable {ctx scope : List Nat} {gs : List Goal}

private theorem Fact.truth (fact : Fact L M ρ n p) (lab : L p = some f) : f.holds M ρ := by
  obtain ⟨_, h, _, ok⟩ := fact
  cases Option.some.inj (h.symm.trans lab)
  exact ok

private theorem Facts.add (hs : Facts L M ρ n ctx) (new : Fact L M ρ n p) :
    Facts L M ρ n (ctx ++ [p]) := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact hs q h
  · obtain rfl := List.mem_singleton.mp h
    exact new

private theorem Available.fresh (hs : Available ρ n scope) (x : ι) :
    Available (extend ρ n x) (n+1) ((n+1) :: scope) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | old
  · exact ⟨Nat.succ_pos _, Nat.le_refl _, x, by simp [extend]⟩
  · obtain ⟨pos, le, y, hit⟩ := hs i old
    exact ⟨pos, Nat.le_succ_of_le le, y, by simp [extend, show i ≠ n+1 by omega, hit]⟩

private theorem Facts.fresh (hs : Facts L M ρ n ctx) (x : ι) :
    Facts L M (extend ρ n x) (n+1) ctx := by
  intro p hp
  obtain ⟨f, lab, bound, ok⟩ := hs p hp
  exact ⟨f, lab, Nat.le_succ_of_le bound, (Formula.fresh M ρ x bound).mpr ok⟩

/-- A waiting sibling keeps its original scope and context when the active
branch consumes a globally fresh number. -/
private theorem Solved.waiting (done : Solved L M (n+1) gs) : Solved L M n gs := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨?_, ih done.2⟩
    intro ρ avail hs f lab bound
    refine done.1 ρ ?_ ?_ f lab (Nat.le_succ_of_le bound)
    · intro i hi
      obtain ⟨pos, le, hit⟩ := avail i hi
      exact ⟨pos, Nat.le_succ_of_le le, hit⟩
    · intro p hp
      obtain ⟨φ, label, le, ok⟩ := hs p hp
      exact ⟨φ, label, Nat.le_succ_of_le le, ok⟩

private theorem step_sound {g : Goal} {t : Tactic} {k : Nat} {next : List Goal}
    (R : Represents w L) (ok : step w n g gs t = some (k, next))
    (done : Solved L M k next) : Solved L M n (g :: gs) := by
  cases t with
  | intro =>
    rw [step] at ok
    split at ok <;> try contradiction
    rename_i a b read
    cases ok
    refine ⟨?_, done.2⟩
    intro ρ avail hs f lab bound
    obtain ⟨x,y,rfl,hx,hy⟩ := R.imp lab read
    obtain ⟨bx,by'⟩ := Nat.max_le.mp bound
    intro premise
    exact done.1 ρ avail (hs.add ⟨x,hx,bx,premise⟩) y hy by'
  | split =>
    rw [step] at ok
    split at ok <;> try contradiction
    rename_i a b read
    cases ok
    refine ⟨?_, done.2.2⟩
    intro ρ avail hs f lab bound
    obtain ⟨x,y,rfl,hx,hy⟩ := R.conj lab read
    obtain ⟨bx,by'⟩ := Nat.max_le.mp bound
    exact ⟨done.1 ρ avail hs x hx bx, done.2.1 ρ avail hs y hy by'⟩
  | exact h =>
    rw [step] at ok
    split at ok <;> try contradiction
    rename_i hit
    cases ok
    exact ⟨fun _ _ hs _ lab _ => (hs _ (hyp_mem hit)).truth lab, done⟩
  | apply h =>
    rw [step] at ok
    obtain ⟨p,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i a b read
    split at ok <;> try contradiction
    subst b
    cases ok
    refine ⟨?_, done.2⟩
    intro ρ avail hs f lab _
    obtain ⟨φ,label,le,impl⟩ := hs p (hyp_mem hit)
    obtain ⟨x,y,rfl,hx,hy⟩ := R.imp label read
    cases Option.some.inj (hy.symm.trans lab)
    exact impl (done.1 ρ avail hs x hx (Nat.max_le.mp le).1)
  | cases h =>
    rw [step] at ok
    obtain ⟨p,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i a b read
    cases ok
    refine ⟨?_, done.2⟩
    intro ρ avail hs
    obtain ⟨φ,label,le,both⟩ := hs p (hyp_mem hit)
    obtain ⟨x,y,rfl,hx,hy⟩ := R.conj label read
    obtain ⟨bx,by'⟩ := Nat.max_le.mp le
    have added := (hs.add (p := a) ⟨x,hx,bx,both.1⟩).add (p := b) ⟨y,hy,by',both.2⟩
    rw [List.append_assoc] at added
    exact done.1 ρ avail added
  | mp h j =>
    rw [step] at ok
    obtain ⟨p,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i a b read
    split at ok <;> try contradiction
    rename_i arg
    cases ok
    refine ⟨?_, done.2⟩
    intro ρ avail hs
    obtain ⟨φ,label,le,impl⟩ := hs p (hyp_mem hit)
    obtain ⟨x,y,rfl,hx,hy⟩ := R.imp label read
    have result := impl ((hs a (hyp_mem arg)).truth hx)
    exact done.1 ρ avail (hs.add ⟨y,hy,(Nat.max_le.mp le).2,result⟩)
  | generalize i =>
    rw [step] at ok
    obtain ⟨q,entry,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    subst i
    cases ok
    refine ⟨?_, Solved.waiting done.2⟩
    intro ρ avail hs f lab _
    obtain ⟨body,rfl,inst⟩ := R.specialize lab entry
    intro x
    have val : extend ρ n x (n+1) = some x := by simp [extend]
    exact (body.holds_specialize M val).mp
      (done.1 _ (avail.fresh x) (hs.fresh x) _ inst (body.level_specialize (Nat.succ_pos _)))
  | atIndex h i =>
    rw [step] at ok
    obtain ⟨p,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨q,entry,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i member
    cases ok
    refine ⟨?_, done.2⟩
    intro ρ avail hs
    obtain ⟨pos,le,x,val⟩ := avail i member
    obtain ⟨φ,label,_,univ⟩ := hs p (hyp_mem hit)
    obtain ⟨body,rfl,inst⟩ := R.specialize label entry
    have result := (body.holds_specialize M val).mpr (univ x)
    exact done.1 ρ avail (hs.add ⟨_,inst,Nat.le_trans (body.level_specialize pos) le,result⟩)

private theorem run_solved {ts : List Tactic} (R : Represents w L) (M : Interpretation ι)
    (ok : run w ts n gs = true) : Solved L M n gs := by
  induction ts generalizing n gs with
  | nil => cases gs <;> first | trivial | contradiction
  | cons t ts ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      rw [run] at ok
      split at ok <;> try contradiction
      rename_i k next transition
      exact step_sound R transition (ih ok)

/-- Any complete script starting at a single closed, represented goal is
sound. No assumption of nonemptiness, including for vacuous quantifiers. -/
theorem run_sound {ts : List Tactic} (R : Represents w L) (lab : L p = some f)
    (closed : f.level = 0) (ok : run w ts 0 [⟨p, [], []⟩] = true)
    (M : Interpretation ι) (ρ : Env ι) : f.holds M ρ := by
  have done := run_solved R M ok
  exact done.1 ρ (by simp [Available]) (by simp [Facts]) f lab (Nat.le_of_eq closed)

/-- Soundness for the actual pointer comparisons and packed tactic triples
of the model, conditional only on syntactic correspondence and closure. -/
theorem check_sound (R : Represents w L) (root : w[1]?.bind L = some f)
    (closed : f.level = 0) (ok : check w = true)
    (M : Interpretation ι) (ρ : Env ι) : f.holds M ρ := by
  obtain ⟨p,addr,lab⟩ := Option.bind_eq_some_iff.mp root
  cases e : script w <;> simp only [check, addr, e, Bool.false_eq_true] at ok
  exact run_sound R lab closed ok M ρ

theorem verify_spec {c : Certificate} (ok : verify w c f = true) :
    Represents w (labels c) ∧ w[1]?.bind (labels c) = some f ∧ f.level = 0 ∧ check w = true := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨closed,root⟩,all⟩,pass⟩ := ok
  refine ⟨?_,root,closed,pass⟩
  intro p φ lab
  have mem : (p,φ) ∈ c := by
    obtain ⟨pre,post,rfl,_⟩ := List.lookup_eq_some_iff.mp lab
    simp
  exact List.all_eq_true.mp all _ mem

/-- No assumptions on the packed frame, the syntax certificate or the
interpretation. A successful `verify` implies the claimed formula holds. -/
theorem verify_sound {c : Certificate} (ok : verify w c f = true)
    (M : Interpretation ι) (ρ : Env ι) : f.holds M ρ := by
  obtain ⟨R,root,closed,pass⟩ := verify_spec ok
  exact check_sound R root closed pass M ρ

/-! ## Packed examples

Words from the reference `scripts/form_logic.py` (with explicit parameters
for mutations). These tests exercise decoding as well as the stack rules.
-/
namespace Regression

/-- `(forall i. P[i] & (P[i] -> Q[i])) -> forall j. Q[j] & Q[j]`.
`intro; generalize x; split; at 1 x; cases 2; mp 4 3; exact 5;
at 1 x; cases 2; apply 4; exact 3`. Both children inherit `x`. -/
def indexedFrame : Frame :=
  [11,524350, 0,0,0, 6,0,1, 1,0,0, 7,1,1, 4,2,0, 5,4,3, 2,5,0, 7,1,1, 4,2,0, 3,4,0, 2,3,0,
   0,0,0, 4,524323,0, 0,0,0, 4,524329,0, 1,524326,524332, 2,524326,524335,
   3,524368,1, 2,524332,524332, 3,524369,1, 1,524341,524347,
   4,524323,1, 4,524329,1, 1,524353,524356, 2,524353,524359, 2,524356,524356,
   524362,524365]

def premise : Body := .conj (.pred 0) (.imp (.pred 0) (.pred 1))
def conclusion : Body := .conj (.pred 1) (.pred 1)
def indexedGoal : Formula := .imp (.all premise) (.all conclusion)

def indexedLabels : Certificate :=
  [(524323,.atom 0), (524329,.atom 1), (524341,.all premise), (524347,.all conclusion),
   (524350,indexedGoal), (524353,.indexed 0 1), (524356,.indexed 1 1),
   (524359,.imp (.indexed 0 1) (.indexed 1 1)),
   (524362,premise.specialize 1), (524365,conclusion.specialize 1)]

theorem all_rules_verified : verify indexedFrame indexedLabels indexedGoal = true := by decide

/-- An interned universal can be used by `exact` even when its row is empty. -/
theorem empty_table_verified :
    let f := Formula.all (.pred 0)
    verify [2,524305, 0,0,0, 2,1,0, 0,0,0, 4,524296,0, 3,524308,0, 1,524302,524302]
      [(524302,f), (524305,.imp f f)] (.imp f f) = true := by decide

/-- `A -> A & A` with one child pending, `A -> A` with an extra step,
and `(A -> A) & A` trying to reuse the first child's assumption. -/
theorem reject_bad_stacks :
    check [3,524305, 0,0,0, 1,0,0, 2,1,0, 0,0,0, 2,524299,524299, 1,524299,524302] = false ∧
    check [3,524302, 0,0,0, 2,1,0, 0,0,0, 0,0,0, 1,524299,524299] = false ∧
    check [4,524308, 1,0,0, 0,0,0, 2,1,0, 2,1,0, 0,0,0, 1,524302,524302, 2,524305,524302] = false :=
  by decide

/-- Earlier in the script does not mean in scope: the second `at 1 x`
in `intro; split; generalize x; at 1 x; exact 2; at 1 x; exact 2` fails.
The alleged result is false when the index type is empty and A is false. -/
theorem reject_sibling_index :
    check [7,524320, 0,0,0, 1,0,0, 6,0,1, 7,1,1, 2,2,0, 7,1,1, 2,2,0,
      0,0,0, 3,524323,1, 2,524314,524311, 1,524314,524317, 524311] = false ∧
    ¬ Formula.holds (ι := Empty) ⟨fun _ => False, fun _ _ => False⟩ (fun _ => none)
      (.imp (.all (.atom 0)) (.conj (.all (.atom 0)) (.atom 0))) :=
  ⟨by decide, fun h => (h (fun x => nomatch x)).2⟩

/-- Two sibling proofs of `forall i. P[i] -> P[i]`. -/
def siblings (second : Nat) : Frame :=
  [7,524323, 1,0,0, 6,0,1, 0,0,0, 2,1,0, 6,0,second, 0,0,0, 2,1,0,
   0,0,0, 4,524311,0, 1,524314,524314, 3,524338,2, 2,524320,524320,
   4,524311,1, 1,524326,524326, 4,524311,2, 1,524332,524332, 524329,524335]

theorem freshness_is_global :
    check (siblings 2) = true ∧ check (siblings 1) = false ∧ check (siblings 3) = false := by decide

/-- `((forall x. P[x]) -> A) -> forall y. P[y] -> A`. After applying the
first assumption, a fresh index cannot use `P[y]` as its own instance. -/
theorem reject_capture :
    check [6,524329, 0,0,0, 6,0,1, 0,0,0, 3,1,0, 6,0,2, 2,2,0,
      0,0,0, 4,524308,0, 3,524344,2, 0,0,0, 1,524314,524317, 1,524311,524317,
      3,524346,2, 1,524320,524326, 4,524308,1, 4,524308,2, 1,524332,524317,
      1,524335,524317, 524332,524335,524338,524341] = false := by decide

/-- `(forall i. P[i]) -> forall j. Q[j]`, with the last table cell exposed. -/
def mismatch (last : Nat) : Frame :=
  [4,524320, 0,0,0, 6,0,1, 7,1,1, 2,2,0, 0,0,0, 4,524302,0, 3,524329,1,
   0,0,0, 4,524311,0, 3,524330,1, 1,524308,524317, 4,524302,1, 4,524311,1, 524323,last]

/-- Redirecting Q's instance to P's fools the bare address comparison, but
no certificate can verify the false implication. This is not parser output. -/
theorem forged_table :
    check (mismatch 524326) = false ∧ check (mismatch 524323) = true ∧
    ∀ c, verify (mismatch 524323) c (.imp (.all (.pred 0)) (.all (.pred 1))) = false := by
  refine ⟨by decide, by decide, ?_⟩
  intro c
  cases ok : verify (mismatch 524323) c (.imp (.all (.pred 0)) (.all (.pred 1))) with
  | false => rfl
  | true =>
    have h := verify_sound ok (ι := Unit) ⟨fun _ => False, fun p _ => p = 0⟩ (fun _ => none)
    have bad : (1 : Nat) = 0 := h (fun _ => rfl) ()
    contradiction

end Regression
end FormLang.Stage2.LogicCheck
