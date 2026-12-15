import FormLang.Ledger
import FormLang.Stage2.LogicCheck

/-!
The ledger and ordered `use` translations of `bootstrap/logic_source.form`
and `bootstrap/module.form`, starting at parsed, name-resolved logic syntax.
All packed proofs go through `LogicCheck.verify`. This does not verify a
parser, the guest interner, a module's non-logic jobs, or machine execution.
-/
namespace FormLang.Stage2.LogicLedger
open LogicCheck

/-! ## Source and meaning -/

/-- Names are whole identifier IDs, not truncated keyword hashes. Outside a
binder `extra` is a universal body. Inside it `extra p` denotes predicate
`p` at the bound variable. Thus there is neither nesting nor a free index. -/
inductive Expr (α : Type) where
  | name (p : Nat)
  | ledger (path : List Nat)
  | extra (a : α)
  | imp (a b : Expr α)
  | conj (a b : Expr α)

abbrev Binder := Expr Nat
abbrev Statement := Expr Binder
abbrev Assignment := Nat → Ledger

/-- `Holds[X,Y,...]` checks each named assumption in the concatenation. -/
def holds (d : Assignment) (path : List Nat) : Prop := Ledger.Holds (path.flatMap d)

universe u
variable {ι : Type u} {α β : Type}

def Expr.eval (M : Interpretation ι) (d : Assignment) (more : α → Prop) : Expr α → Prop
  | .name p => M.atom p
  | .ledger path => holds d path
  | .extra a => more a
  | .imp a b => a.eval M d more → b.eval M d more
  | .conj a b => a.eval M d more ∧ b.eval M d more

def denotes (M : Interpretation ι) (d : Assignment) (s : Statement) : Prop :=
  s.eval M d fun body => ∀ x, body.eval M d (fun p => M.pred p x)

/-! ## Symbolic interning and the three passes

The certificate's atom numbers can be chosen independently of guest
addresses. Use positions in one common key pool, also reserving the tails
that can appear when dropping X. This makes the private head distinct from
all user names and ledger keys, without assuming any freshness of the input.
-/

private inductive Key where
  | unit | head | user (p : Nat) | ledger (path : List Nat)
  deriving DecidableEq

private def Key.tail : Key → Key
  | .ledger path => .ledger path.tail
  | k => k

private def Expr.keys (more : α → List Key) : Expr α → List Key
  | .name p => [.user p]
  | .ledger path => [.ledger path]
  | .extra a => more a
  | .imp a b | .conj a b => a.keys more ++ b.keys more

private def binderKeys : Binder → List Key := Expr.keys (fun p => [.user p])
private def keys : Statement → List Key := Expr.keys binderKeys
private def pool (ks : List Key) := Key.unit :: Key.head :: (ks ++ ks.map Key.tail)
private def intern (ks : List Key) (k : Key) := (pool ks).idxOf k
private def readKey (ks : List Key) (i : Nat) := (pool ks)[i]?.getD .unit

private theorem read_intern {ks : List Key} {k : Key} (mem : k ∈ pool ks) :
    readKey ks (intern ks k) = k := by
  have h := List.idxOf_lt_length_of_mem mem
  unfold readKey intern
  rw [List.getElem?_eq_getElem h, List.getElem_idxOf h]
  rfl

private theorem in_pool {ks : List Key} {k : Key} (mem : k ∈ ks) : k ∈ pool ks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem))

private theorem tail_in_pool {ks : List Key} {k : Key} (mem : k ∈ ks) : k.tail ∈ pool ks :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem mem)))

inductive Pass where
  | original
  | nil (x : Nat)
  | cons (x : Nat)

private def Key.mentions (x : Nat) : Key → Bool
  | .ledger path => decide (x ∈ path)
  | _ => false

private def Pass.allowed : Pass → Key → Bool
  | .nil x, .ledger path | .cons x, .ledger path => decide (x ∉ path.tail)
  | _, _ => true

/-- X occurs at least once, and each ledger expression mentioning X starts
with X and never repeats it. This includes occurrences below `forall`. -/
def admissible (x : Nat) (s : Statement) : Bool :=
  (keys s).any (Key.mentions x) && (keys s).all (Pass.allowed (.nil x))

private structure Ops (β : Type) where
  atom : Nat → β
  imp : β → β → β
  conj : β → β → β

private def Ops.base (o : Ops β) (ks : List Key) : List Nat → β
  | [] => let u := o.atom (intern ks .unit); o.imp u u
  | y :: ys => o.atom (intern ks (.ledger (y :: ys)))

private def Ops.expand (o : Ops β) (ks : List Key) (m : Pass) (path : List Nat) : β :=
  match m, path with
  | .nil x, y :: ys => if y = x then o.base ks ys else o.base ks path
  | .cons x, y :: _ =>
    if y = x then o.conj (o.atom (intern ks .head)) (o.base ks path) else o.base ks path
  | _, _ => o.base ks path

private def Expr.lower (o : Ops β) (ks : List Key) (m : Pass) (more : α → β) : Expr α → β
  | .name p => o.atom (intern ks (.user p))
  | .ledger path => o.expand ks m path
  | .extra a => more a
  | .imp a b => o.imp (a.lower o ks m more) (b.lower o ks m more)
  | .conj a b => o.conj (a.lower o ks m more) (b.lower o ks m more)

private def formulaOps : Ops Formula := ⟨.atom, .imp, .conj⟩
private def bodyOps : Ops Body := ⟨.atom, .imp, .conj⟩

def translate (m : Pass) (s : Statement) : Formula :=
  let ks := keys s
  s.lower formulaOps ks m fun body =>
    .all (body.lower bodyOps ks m (fun p => .pred (intern ks (.user p))))

/-- The guest constructs the conjunction only after parsing all three
passes. The implication has the *original* statement as its premise. -/
def obligations (x : Nat) (s : Statement) : Formula :=
  .conj (translate (.nil x) s) (.imp (translate .original s) (translate (.cons x) s))

/-! ## Substitution into finite ledgers -/

def assign (d : Assignment) (x : Nat) (l : Ledger) : Assignment :=
  fun y => if y = x then l else d y

def Pass.act (d : Assignment) (head : Assumption) : Pass → Assignment
  | .original => d
  | .nil x => assign d x []
  | .cons x => assign d x (head :: d x)

variable {ks : List Key} {x : Nat} {path : List Nat} {M : Interpretation ι}
  {d : Assignment} {head : Assumption} {m : Pass}

private theorem flatMap_assign (d : Assignment) (l : Ledger) (absent : x ∉ path) :
    path.flatMap (assign d x l) = path.flatMap d := by
  induction path with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at absent
    rw [List.flatMap_cons, List.flatMap_cons, ih absent.2]
    rw [show assign d x l y = d y by simp [assign, Ne.symm absent.1]]

private theorem holds_nil (d : Assignment) (absent : x ∉ path) :
    holds (assign d x []) (x :: path) ↔ holds d path := by
  unfold holds
  rw [List.flatMap_cons, flatMap_assign d _ absent]
  simp [assign]

private theorem holds_cons (d : Assignment) (head : Assumption) (absent : x ∉ path) :
    holds (assign d x (head :: d x)) (x :: path) ↔ head.stmt ∧ holds d (x :: path) := by
  unfold holds
  rw [List.flatMap_cons, flatMap_assign d _ absent, List.flatMap_cons]
  simp [assign, Ledger.Holds]

private def lift (M : Interpretation ι) (d : Assignment) (head : Assumption) (ks : List Key) :
    Interpretation ι where
  atom n := match readKey ks n with
    | .unit => False
    | .head => head.stmt
    | .user p => M.atom p
    | .ledger path => holds d path
  pred n i := match readKey ks n with
    | .user p => M.pred p i
    | _ => False

/-- Shared connective laws for ordinary formulas and formulas below a binder. -/
private structure Models (o : Ops β) (E : β → Prop) (I : Interpretation ι) : Prop where
  atom : ∀ p, E (o.atom p) ↔ I.atom p
  imp : ∀ a b, E (o.imp a b) ↔ (E a → E b)
  conj : ∀ a b, E (o.conj a b) ↔ E a ∧ E b

variable {o : Ops β} {E : β → Prop}

private theorem Models.base_ok (R : Models o E (lift M d head ks))
    (mem : Key.ledger path ∈ pool ks) : E (o.base ks path) ↔ holds d path := by
  cases path with
  | nil =>
    rw [Ops.base, R.imp]
    exact ⟨fun _ => Ledger.holds_nil, fun _ p => p⟩
  | cons y ys =>
    rw [Ops.base, R.atom]
    simp only [lift, read_intern mem]

private theorem Models.expand_ok (R : Models o E (lift M d head ks))
    (mem : Key.ledger path ∈ ks) (legal : m.allowed (.ledger path) = true) :
    E (o.expand ks m path) ↔ holds (m.act d head) path := by
  have base := R.base_ok (in_pool mem)
  cases path with
  | nil => cases m <;> exact base
  | cons y ys =>
    cases m with
    | original => exact base
    | nil x =>
      have hx : x ∉ ys := of_decide_eq_true legal
      rw [Ops.expand, Pass.act]
      split
      · subst y
        exact (R.base_ok (path := ys) (tail_in_pool mem)).trans (holds_nil d hx).symm
      · rename_i ne
        have absent : x ∉ y :: ys := by simp [Ne.symm ne, hx]
        unfold holds
        rw [flatMap_assign d _ absent]
        exact base
    | cons x =>
      have hx : x ∉ ys := of_decide_eq_true legal
      rw [Ops.expand, Pass.act]
      split
      · subst y
        rw [R.conj, R.atom, base]
        have live : Key.head ∈ pool ks := by simp [pool]
        simp only [lift, read_intern live]
        exact (holds_cons d head hx).symm
      · rename_i ne
        have absent : x ∉ y :: ys := by simp [Ne.symm ne, hx]
        unfold holds
        rw [flatMap_assign d _ absent]
        exact base

private def Covers (ks : List Key) (m : Pass) (sub : List Key) : Prop :=
  ∀ k ∈ sub, k ∈ ks ∧ m.allowed k = true

private theorem lower_ok {refs : α → List Key} {lower : α → β} {meaning : α → Prop}
    (R : Models o E (lift M d head ks))
    (external : ∀ a, Covers ks m (refs a) → (E (lower a) ↔ meaning a))
    (e : Expr α) (cover : Covers ks m (e.keys refs)) :
    E (e.lower o ks m lower) ↔ e.eval M (m.act d head) meaning := by
  induction e with
  | name p =>
    have live := in_pool (cover (.user p) (by simp [Expr.keys])).1
    rw [Expr.lower, R.atom, Expr.eval]
    simp only [lift, read_intern live]
  | ledger path =>
    obtain ⟨mem,legal⟩ := cover (.ledger path) (by simp [Expr.keys])
    exact R.expand_ok mem legal
  | extra a => exact external a cover
  | imp a b left right | conj a b left right =>
    have ha := left (fun k hk => cover k (List.mem_append_left _ hk))
    have hb := right (fun k hk => cover k (List.mem_append_right _ hk))
    simp only [Expr.lower, Expr.eval, R.imp, R.conj, ha, hb]

variable {s : Statement} {w : Frame} {c : Certificate}

private theorem translate_ok (M : Interpretation ι) (d : Assignment) (head : Assumption)
    (legal : (keys s).all m.allowed = true) :
    (translate m s).holds (lift M d head (keys s)) (fun _ => none) ↔
    denotes M (m.act d head) s := by
  let I := lift M d head (keys s)
  have R : Models formulaOps (Formula.holds I (fun _ => none)) I :=
    ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  unfold translate denotes
  refine lower_ok (refs := binderKeys) R ?_ s (fun k hk => ⟨hk, List.all_eq_true.mp legal k hk⟩)
  intro body cover
  apply forall_congr'
  intro i
  have B : Models bodyOps (Body.holds I i) I :=
    ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  refine lower_ok (refs := fun p => [.user p]) B ?_ body cover
  intro p ok
  have live := in_pool (ok (.user p) (by simp)).1
  simp only [Body.holds, I, lift, read_intern live]

private theorem original_allowed (s : Statement) : (keys s).all Pass.original.allowed = true :=
  List.all_eq_true.mpr fun k _ => by cases k <;> rfl

/-- No induction prefix. Even a whole ledger key represented by one opaque
atom can be interpreted as the conjunction over its concatenated lists. -/
theorem direct_sound (ok : verify w c (translate .original s) = true)
    (M : Interpretation ι) (d : Assignment) : denotes M d s :=
  (translate_ok M d ⟨"",True⟩ (original_allowed s)).mp (verify_sound ok _ _)

/-- A single packed proof establishes both obligations for *every* tail and
fresh head, including beneath quantifiers and in implication antecedents. -/
theorem obligations_sound (allowed : admissible x s = true)
    (ok : verify w c (obligations x s) = true) (M : Interpretation ι) (d : Assignment)
    (head : Assumption) :
    denotes M (assign d x []) s ∧ (denotes M d s → denotes M (assign d x (head :: d x)) s) := by
  have nil := (Bool.and_eq_true_iff.mp allowed).2
  have cons : (keys s).all (Pass.cons x).allowed = true := by
    apply List.all_eq_true.mpr
    intro k hk
    have permitted := List.all_eq_true.mp nil k hk
    cases k <;> exact permitted
  have proof := verify_sound ok (lift M d head (keys s)) (fun _ => none)
  exact ⟨(translate_ok M d head nil).mp proof.1, fun ih =>
    (translate_ok M d head cons).mp (proof.2 ((translate_ok M d head (original_allowed s)).mpr ih))⟩

private theorem assign_self (d : Assignment) (x : Nat) : assign d x (d x) = d := by
  funext y
  by_cases e : y = x <;> simp [assign, e]

private theorem assign_cons (d : Assignment) (x : Nat) (h : Assumption) (t : Ledger) :
    assign (assign d x t) x (h :: assign d x t x) = assign d x (h :: t) := by
  funext y
  by_cases e : y = x <;> simp [assign, e]

/-- Discharge the induction hypothesis by genuine structural induction on
`FormLang.Ledger`, not by assuming an instance of the desired statement. -/
theorem induction_sound (allowed : admissible x s = true)
    (ok : verify w c (obligations x s) = true) (M : Interpretation ι) (d : Assignment) :
    denotes M d s := by
  have every (l : Ledger) : denotes M (assign d x l) s := by
    induction l with
    | nil => exact (obligations_sound allowed ok M d ⟨"",True⟩).1
    | cons h t ih =>
      have step := (obligations_sound allowed ok M (assign d x t) h).2 ih
      rw [assign_cons] at step
      exact step
  simpa only [assign_self] using every (d x)

/-! ## Ordered logical declarations

`module.form` prefixes the earlier statements in `use` order, appending
neither their dependencies nor their proofs. We also check the corresponding
intro prefix in the packed script. `induction` must be the first directive
in the logic job, so no `use` can accompany it.
-/

structure Job where
  name : Nat
  claim : Statement
  frame : Frame
  certificate : Certificate
  uses : List Nat := []
  inductOn : Option Nat := none

abbrev Earlier := List (Nat × Statement)

def addUses (earlier : Earlier) (claim : Statement) : List Nat → Option Statement
  | [] => some claim
  | a :: rest =>
    match earlier.lookup a, addUses earlier claim rest with
    | some premise, some goal => some (.imp premise goal)
    | _, _ => none

/-- One intro per import, followed by the declaration's own tactics. -/
def introPrefix : Nat → List Tactic → Bool
  | 0, _ :: _ => true
  | n+1, .intro :: ts => introPrefix n ts
  | _, _ => false

def Job.check (earlier : Earlier) (j : Job) : Bool :=
  (earlier.lookup j.name).isNone &&
  match j.inductOn with
  | some x => j.uses.isEmpty && admissible x j.claim &&
    verify j.frame j.certificate (obligations x j.claim)
  | none =>
    match addUses earlier j.claim j.uses with
    | none => false
    | some goal => (script j.frame).any (introPrefix j.uses.length) &&
      verify j.frame j.certificate (translate .original goal)

private def checkFrom (earlier : Earlier) : List Job → Bool
  | [] => true
  | j :: rest => j.check earlier && checkFrom ((j.name,j.claim) :: earlier) rest

def checkModule (jobs : List Job) : Bool := checkFrom [] jobs

private def EarlierValid (M : Interpretation ι) (d : Assignment) (earlier : Earlier) : Prop :=
  ∀ n claim, earlier.lookup n = some claim → denotes M d claim

variable {earlier : Earlier} {j : Job} {jobs : List Job}

private theorem EarlierValid.push (valid : EarlierValid M d earlier) (proved : denotes M d j.claim) :
    EarlierValid M d ((j.name, j.claim) :: earlier) := by
  intro n claim hit
  rw [List.lookup_cons] at hit
  split at hit
  · cases hit
    exact proved
  · exact valid n claim hit

private theorem discharge {goal : Statement} {uses : List Nat} (valid : EarlierValid M d earlier)
    (expanded : addUses earlier s uses = some goal) (proved : denotes M d goal) : denotes M d s := by
  induction uses generalizing goal with
  | nil => cases expanded; exact proved
  | cons a rest ih =>
    rw [addUses] at expanded
    split at expanded <;> try contradiction
    rename_i premise next found tail
    cases expanded
    exact ih tail (proved (valid a premise found))

private theorem job_sound (valid : EarlierValid M d earlier) (ok : j.check earlier = true) :
    denotes M d j.claim := by
  unfold Job.check at ok
  obtain ⟨_,pass⟩ := Bool.and_eq_true_iff.mp ok
  split at pass
  · obtain ⟨guarded,proof⟩ := Bool.and_eq_true_iff.mp pass
    exact induction_sound (Bool.and_eq_true_iff.mp guarded).2 proof M d
  · split at pass <;> try contradiction
    rename_i goal expanded
    exact discharge valid expanded (direct_sound (Bool.and_eq_true_iff.mp pass).2 M d)

private theorem checkFrom_sound (valid : EarlierValid M d earlier)
    (ok : checkFrom earlier jobs = true) : ∀ j ∈ jobs, denotes M d j.claim := by
  induction jobs generalizing earlier with
  | nil => simp
  | cons j jobs ih =>
    obtain ⟨pass,rest⟩ := Bool.and_eq_true_iff.mp ok
    have current := job_sound valid pass
    intro k hk
    rcases List.mem_cons.mp hk with rfl | later
    · exact current
    · exact ih (valid.push current) rest k later

/-- Every logical declaration holds, for all interpretations (possibly
empty index type) and all assignments of finite ledgers. There is no ambient
assumption about imports: validity starts at the empty environment and
grows only by checking the current job before any dependent job. -/
theorem module_sound (ok : checkModule jobs = true) (M : Interpretation ι) (d : Assignment) :
    ∀ j ∈ jobs, denotes M d j.claim :=
  checkFrom_sound (earlier := []) (by simp [EarlierValid]) ok

/-! ## Two real jobs from `FormLang/Ledger.form`

The reference packer `scripts/form_logic.py` supplies these word fixtures.
X, Y and P have source IDs 0, 1 and 2. Private unit/head have certificate
IDs 0 and 1. The first occurrences of XY, X and Y have IDs 2, 3 and 4.
-/
namespace Regression

def decompose : Job where
  name := 10
  claim := .imp (.ledger [0,1]) (.conj (.ledger [0]) (.ledger [1]))
  inductOn := some 0
  frame :=
    [16,524383, 1,0,0, 0,0,0, 1,0,0, 0,0,0, 2,2,0, 2,1,0, 0,0,0, 0,0,0,
     4,2,0, 5,1,4, 4,5,0, 1,0,0, 1,0,0, 2,3,0, 2,6,0, 2,7,0,
     0,0,0, 0,0,0, 0,0,0, 2,524341,524344, 1,524338,524347,
     0,0,0, 1,524353,524353, 2,524356,524344, 1,524344,524359,
     0,0,0, 2,524365,524338, 2,524365,524341, 2,524371,524344,
     1,524368,524374, 1,524350,524377, 2,524362,524380]
  certificate :=
    let u := Formula.atom 0
    let h := Formula.atom 1
    let xy := Formula.atom 2
    let x := Formula.atom 3
    let y := Formula.atom 4
    let original := Formula.imp xy (.conj x y)
    let nil := Formula.imp y (.conj (.imp u u) y)
    let cons := Formula.imp (.conj h xy) (.conj (.conj h x) y)
    [(524338,xy), (524341,x), (524344,y), (524347,.conj x y), (524350,original),
     (524353,u), (524356,.imp u u), (524359,.conj (.imp u u) y), (524362,nil),
     (524365,h), (524368,.conj h xy), (524371,.conj h x), (524374,.conj (.conj h x) y),
     (524377,cons), (524380,.imp original cons), (524383,.conj nil (.imp original cons))]

def weaken : Job where
  name := 11
  claim := .imp (.imp (.ledger [0]) (.name 2)) (.imp (.ledger [0,1]) (.name 2))
  uses := [10]
  frame :=
    [7,524338, 0,0,0, 0,0,0, 0,0,0, 5,1,3, 4,4,0, 3,2,0, 2,5,0,
     0,0,0, 0,0,0, 0,0,0, 2,524314,524317, 1,524311,524320,
     0,0,0, 1,524314,524326, 1,524311,524326, 1,524329,524332, 1,524323,524335]
  certificate :=
    let xy := Formula.atom 2
    let x := Formula.atom 3
    let y := Formula.atom 4
    let p := Formula.atom 6
    let premise := Formula.imp xy (.conj x y)
    let goal := Formula.imp (.imp x p) (.imp xy p)
    [(524311,xy), (524314,x), (524317,y), (524320,.conj x y), (524323,premise),
     (524326,p), (524329,.imp x p), (524332,.imp xy p), (524335,goal),
     (524338,.imp premise goal)]

theorem decompose_checked : decompose.check [] = true := by decide +kernel

theorem weaken_checked : weaken.check [(decompose.name, decompose.claim)] = true := by decide +kernel

theorem jobs_checked : checkModule [decompose, weaken] = true := by
  simp only [checkModule, checkFrom, decompose_checked, weaken_checked, Bool.and_self]

/-- The induction job directly proves one direction of the append law. -/
theorem checked_decompose (X Y : Ledger) : (X ++ Y).Holds → X.Holds ∧ Y.Holds := by
  have h := module_sound jobs_checked (ι := Empty) ⟨fun _ => False, fun _ _ => False⟩
    (fun n => if n = 0 then X else Y) decompose (by simp)
  simpa [denotes, decompose, Expr.eval, holds] using h

/-- Consequence of those checked jobs for actual `FormLang.Ledger` values. -/
theorem checked_weaken (X Y : Ledger) (P : Prop) :
    (X.Holds → P) → (X ++ Y).Holds → P := by
  have h := module_sound jobs_checked (ι := Empty) ⟨fun _ => P, fun _ _ => False⟩
    (fun n => if n = 0 then X else Y) weaken (by simp)
  simpa [denotes, weaken, Expr.eval, holds] using h

/-- Absent, repeated or non-leading X is rejected, even below a binder. -/
theorem induction_guards :
    admissible 0 (.ledger [1]) = false ∧ admissible 0 (.ledger [1,0]) = false ∧
    admissible 0 (.extra (.ledger [0,0])) = false ∧
    admissible 0 (.extra (.ledger [0,1,1])) = true := by decide

/-- No proof of `Head -> Holds[X]` by induction can exploit a user name
that happens to have the same numeric ID as the private cons head. -/
theorem no_head_alias (w : Frame) (c : Certificate) :
    verify w c (obligations 0 (.imp (.name 1) (.ledger [0]))) = false := by
  cases ok : verify w c (obligations 0 (.imp (.name 1) (.ledger [0]))) with
  | false => rfl
  | true =>
    have h := induction_sound (ι := Empty) (by decide) ok
      ⟨fun _ => True, fun _ _ => False⟩ (fun _ => [⟨"bad", False⟩])
    have bad : False := h True.intro ⟨"bad",False⟩ (by simp)
    contradiction

/-- Forward and self references, a broken dependency, a duplicate name,
and combining imports with induction do not produce a checked proof. -/
theorem import_guards :
    checkModule [weaken, decompose] = false ∧ checkModule [{weaken with name := 10}] = false ∧
    checkModule [{decompose with certificate := []}, weaken] = false ∧
    Job.check [(10,decompose.claim)] {weaken with name := 10} = false ∧
    Job.check [(11,weaken.claim)] {decompose with uses := [11]} = false := by decide

end Regression
end FormLang.Stage2.LogicLedger
