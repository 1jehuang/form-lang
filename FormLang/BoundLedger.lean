import FormLang.Pareto

/-! A lower bound with named restrictions on **competitors**. The interface,
    specification and pointwise objective stay fixed throughout a comparison.
    Names are diagnostic only; the kernel checks predicates, not strings. -/
namespace FormLang.BoundLedger
variable {R : Type} {I : Iface R}

abbrev Program (I : Iface R) := Prog I.Op I.St
abbrev Spec (I : Iface R) := I.St → I.St → Prop
abbrev Budget (I : Iface R) := I.St → Cost R

structure Rule (I : Iface R) where
  name : String
  admits : Program I → Prop

variable {S : Spec I} {rs ts : List (Rule I)} {lb : Budget I} {p : Program I}

def Allowed (rs : List (Rule I)) (q : Program I) := ∀ r ∈ rs, r.admits q

def Bound (S : Spec I) (rs : List (Rule I)) (lb : Budget I) : Prop :=
  ∀ q, Meets I S q → Allowed rs q → ∀ s, lb s ≤ cost I q s

/-- Removing assumptions needs a derivation, not a relabeling. -/
theorem Bound.relax (h : Bound S rs lb)
    (justify : ∀ q, Meets I S q → Allowed ts q → Allowed rs q) : Bound S ts lb :=
  fun q ok allowed => h q ok (justify q ok allowed)

theorem Bound.drop (r : Rule I) (h : Bound S (r :: rs) lb)
    (derive : ∀ q, Meets I S q → Allowed rs q → r.admits q) : Bound S rs lb := by
  apply h.relax
  intro q ok rest a ha
  rcases List.mem_cons.mp ha with rfl | mem
  · exact derive q ok rest
  · exact rest a mem

theorem Bound.close (h : Bound S [] lb) : LowerBound I S lb :=
  fun q ok => h q ok (fun _ mem => nomatch mem)

/-- Turn every unproved claim of necessity into an explicit Form assumption. -/
def obligation (S : Spec I) (r : Rule I) : Assumption :=
  ⟨r.name, ∀ q, Meets I S q → r.admits q⟩

def Bound.claim (h : Bound S rs lb) : Claim where
  ledger := rs.map (obligation S)
  concl := LowerBound I S lb
  proof holds q ok := h q ok fun r hr =>
    holds (obligation S r) (List.mem_map_of_mem hr) q ok

/-- Any cheaper correct program must violate at least one listed rule. -/
theorem Bound.escape (h : Bound S rs lb) (ok : Meets I S p)
    (s : I.St) (r : R) (cheap : (cost I p s).get r < (lb s).get r) :
    ∃ rule ∈ rs, ¬ rule.admits p := by
  apply Classical.byContradiction
  intro no
  refine Nat.not_lt_of_ge (h p ok ?_ s r) cheap
  intro a mem
  exact Classical.byContradiction (fun bad => no ⟨a, mem, bad⟩)

/-- To show a retained rule indispensable *for this floor*, exhibit a
    cheaper implementation satisfying every other rule. -/
def Essential (S : Spec I) (rs : List (Rule I)) (lb : Budget I) (a : Rule I) :=
  ∃ q, Meets I S q ∧ (∀ b ∈ rs, b ≠ a → b.admits q) ∧
    ∃ s r, (cost I q s).get r < (lb s).get r

/-- Inclusion-minimal among subsets of the listed predicates, not a
    minimum cardinality claim over every possible formulation. -/
theorem minimal (witness : ∀ a ∈ rs, Essential S rs lb a)
    (sub : ts ⊆ rs) (valid : Bound S ts lb) : rs ⊆ ts := by
  intro a ha
  obtain ⟨q, ok, other, s, r, cheap⟩ := witness a ha
  obtain ⟨b, hb, bad⟩ := valid.escape ok s r cheap
  by_cases e : b = a
  · exact e ▸ hb
  · exact False.elim (bad (other b (sub hb) e))

/-- A bound can also survive relaxing a restriction if every excluded
    correct program can be simulated at no higher cost. -/
theorem Bound.simulate (h : Bound S rs lb)
    (sim : ∀ q, Meets I S q → Allowed ts q →
      ∃ q', Meets I S q' ∧ Allowed rs q' ∧ ∀ s, cost I q' s ≤ cost I q s) : Bound S ts lb := by
  intro q ok allowed s
  obtain ⟨q', good, admissible, le⟩ := sim q ok allowed
  exact Cost.le_trans (h q' good admissible s) (le s)

/-- The incumbent is a correct program, never a wall-clock sample. -/
structure Bracket (S : Spec I) (rs : List (Rule I)) where
  incumbent : Program I
  correct : Meets I S incumbent
  admitted : Allowed rs incumbent
  floor : Budget I
  valid : Bound S rs floor

namespace Bracket

def gap (c : Bracket S rs) : Budget I := fun s =>
  ⟨fun r => (cost I c.incumbent s).get r - (c.floor s).get r⟩

theorem sum (c : Bracket S rs) (s : I.St) :
    c.floor s + c.gap s = cost I c.incumbent s := by
  apply Cost.ext
  funext r
  exact Nat.add_sub_of_le (c.valid _ c.correct c.admitted s r)

theorem zero (c : Bracket S rs) (hz : ∀ s, c.gap s = 0) :
    OptimalIn I (Allowed rs) S c.incumbent := by
  refine ⟨c.admitted, c.correct, ?_⟩
  intro q allowed ok s
  rw [← c.sum, hz, Cost.add_zero]
  exact c.valid q ok allowed s

theorem optimal (c : Bracket S []) (hz : ∀ s, c.gap s = 0) : Optimal I S c.incumbent := by
  apply optimal_of_gap_zero c.valid.close c.correct
  intro s
  rw [← c.sum s, hz]
  exact Cost.le_refl _

/-- Only compare gaps within one scope. No convergence claim for a sequence
    of unrelated or progressively relaxed bounds. -/
theorem narrows (old new : Bracket S rs)
    (better : ∀ s, cost I new.incumbent s ≤ cost I old.incumbent s)
    (stronger : ∀ s, old.floor s ≤ new.floor s) (s : I.St) : new.gap s ≤ old.gap s := by
  intro r
  have := better s r
  have := stronger s r
  simp only [gap]
  omega

end Bracket
end FormLang.BoundLedger

namespace FormLang.BoundLedger
variable {R : Type} {I : Iface R} {S : Spec I} {lb : Budget I}

/-- A certified interval exposes the maximum savings per resource. -/
theorem Bracket.savings {rs : List (Rule I)} (c : Bracket S rs)
    (q : Program I) (ok : Meets I S q) (admitted : Allowed rs q) (s : I.St) :
    cost I c.incumbent s ≤ cost I q s + c.gap s := by
  rw [← c.sum s]
  exact Cost.add_le_add (c.valid q ok admitted s) (Cost.le_refl _)

/-- Constructive one-pass minimization. A deletion requires a valid bound
    for the larger competitor set. Keeping a rule requires an actual witness
    against deleting it. A resolver may return `none` when neither is known. -/
inductive Decision (S : Spec I) (lb : Budget I) (a : Rule I) (rest : List (Rule I)) where
  | drop (proof : Bound S rest lb)
  | keep (proof : Essential S (a :: rest) lb a)

abbrev Resolver (S : Spec I) (lb : Budget I) :=
  ∀ a rest, Bound S (a :: rest) lb → Option (Decision S lb a rest)

structure Reduced (S : Spec I) (lb : Budget I) (original : List (Rule I)) where
  rules : List (Rule I)
  subset : rules ⊆ original
  valid : Bound S rules lb
  essential : ∀ a ∈ rules, Essential S rules lb a

theorem Reduced.irredundant {rs : List (Rule I)} (c : Reduced S lb rs)
    {ts : List (Rule I)} (sub : ts ⊆ c.rules) (bound : Bound S ts lb) : c.rules ⊆ ts :=
  minimal c.essential sub bound

private theorem reorder {xs ys : List (Rule I)} (perm : ∀ a, a ∈ xs ↔ a ∈ ys)
    (h : Bound S xs lb) : Bound S ys lb :=
  h.relax fun _ _ rest a ha => rest a ((perm a).mp ha)

private theorem restrictWitness {a : Rule I} {xs ys : List (Rule I)}
    (sub : ys ⊆ xs) (h : Essential S xs lb a) : Essential S ys lb a := by
  obtain ⟨q, ok, other, cheap⟩ := h
  exact ⟨q, ok, fun b hb ne => other b (sub hb) ne, cheap⟩

/-- `done` contains the indispensable rules discovered so far. Removing
    more rules cannot invalidate their counterexamples. -/
private def walk (resolve : Resolver S lb) (done todo : List (Rule I))
    (h : Bound S (todo ++ done) lb)
    (seen : ∀ a ∈ done, Essential S (todo ++ done) lb a) :
    Option (Reduced S lb (todo ++ done)) :=
  match todo with
  | [] => some ⟨done, by simp, by simpa using h, by simpa using seen⟩
  | a :: tail => do
    let choice ← resolve a (tail ++ done) h
    match choice with
    | .drop proof =>
      have sub : tail ++ done ⊆ (a :: tail) ++ done := fun _ mem => List.mem_cons_of_mem a mem
      let result ← walk resolve done tail proof (fun b hb => restrictWitness sub (seen b hb))
      return ⟨result.rules, fun _ hx => sub (result.subset hx), result.valid, result.essential⟩
    | .keep proof =>
      have perm : ∀ x, x ∈ (a :: tail) ++ done ↔ x ∈ tail ++ (a :: done) := by
        intro x
        simp only [List.mem_append, List.mem_cons]
        exact ⟨fun h => by rcases h with (ha|ht)|hd; exact .inr (.inl ha); exact .inl ht; exact .inr (.inr hd),
               fun h => by rcases h with ht|ha|hd; exact .inl (.inr ht); exact .inl (.inl ha); exact .inr hd⟩
      have sub : tail ++ (a :: done) ⊆ (a :: tail) ++ done := fun x => (perm x).mpr
      let result ← walk resolve (a :: done) tail (reorder perm h) (by
        intro b hb
        apply restrictWitness sub
        rcases List.mem_cons.mp hb with rfl | mem
        · exact proof
        · exact seen b mem)
      return ⟨result.rules, fun _ hx => sub (result.subset hx), result.valid, result.essential⟩

def minimize {rs : List (Rule I)} (h : Bound S rs lb) (resolve : Resolver S lb) :
    Option (Reduced S lb rs) := by
  simpa only [List.append_nil] using
    walk resolve [] rs (by simpa using h) (fun _ mem => nomatch mem)

end FormLang.BoundLedger

namespace FormLang.BoundLedger
variable {R : Type} {I L : Iface R} {S : Spec I} {rs : List (Rule I)}

/-- Explicit lower-layer claim. Even an empty competitor ledger leaves the
    completeness obligation. A `Claim` with no assumptions is obtained only
    by supplying all proofs, including this bridge. -/
def Bracket.transferClaim (c : Bracket S rs) (A : Impl I L)
    (hz : ∀ s, c.gap s = 0) : Claim where
  ledger := ⟨"Cost-complete implementation", A.Complete⟩ :: c.valid.claim.ledger
  concl := Optimal L (A.pull S) (A.compile c.incumbent)
  proof holds := by
    apply A.optimal_transfer (holds _ (List.mem_cons_self ..))
    have bound : LowerBound I S c.floor :=
      c.valid.claim.proof fun a ha => holds a (List.mem_cons_of_mem _ ha)
    apply optimal_of_gap_zero bound c.correct
    intro s
    rw [← c.sum s, hz]
    exact Cost.le_refl _

/-- Conditional convergence only: a strictly shrinking natural-number gap
    reaches zero after at most its initial value many successful steps.
    This does not produce a step or assume that search always finds one. -/
theorem convergence (seq : Nat → Bracket S rs) (s : I.St) (r : R)
    (step : ∀ n, ((seq (n+1)).gap s).get r ≤ ((seq n).gap s).get r - 1) :
    ∀ n, ((seq 0).gap s).get r ≤ n → ((seq n).gap s).get r = 0 := by
  have le (n : Nat) : ((seq n).gap s).get r ≤ ((seq 0).gap s).get r - n := by
    induction n with
    | zero => simp
    | succ n ih => exact Nat.le_trans (step n) (by omega)
  intro n hn
  have := le n
  omega

end FormLang.BoundLedger

namespace FormLang.BoundLedger
variable {R : Type} {I : Iface R} {S : Spec I} {lb : Budget I} {rs : List (Rule I)}

/-- Display data only. A status is never accepted as evidence. -/
inductive Status where
  | unresolved
  | necessary
  | unnecessary
  | environmental (source : String)
  deriving Repr, DecidableEq, BEq

/-- Evidence for one occurrence, holding every other rule fixed, including
any duplicates. The source label is for readers, not a trusted oracle. -/
inductive Review (S : Spec I) (lb : Budget I) (a : Rule I) (rest : List (Rule I)) where
  | unresolved
  | necessary (proof : ∃ q, Meets I S q ∧ Allowed rest q ∧
      ∃ s r, (cost I q s).get r < (lb s).get r)
  | unnecessary (proof : Bound S rest lb)
  | environmental (source : String) (nonempty : source ≠ "")
      (proof : ∀ q, Meets I S q → a.admits q)

abbrev Reviewer (S : Spec I) (lb : Budget I) :=
  ∀ a rest, Bound S (a :: rest) lb → Review S lb a rest

def Review.status {a : Rule I} {rest : List (Rule I)} : Review S lb a rest → Status
  | .unresolved => .unresolved
  | .necessary _ => .necessary
  | .unnecessary _ => .unnecessary
  | .environmental source _ _ => .environmental source

private def inspectRules (review : Reviewer S lb) (before todo : List (Rule I))
    (valid : Bound S (todo ++ before) lb) : List (String × Status) :=
  match todo with
  | [] => []
  | a :: tail =>
    let row := review a (tail ++ before) valid
    (a.name, row.status) :: inspectRules review (a :: before) tail
      (reorder (by intro x; simp only [List.mem_append,List.mem_cons]; grind) valid)

/-- One diagnostic per declared occurrence. No rule is silently discharged.
Independent deletions need not be jointly sound: use `Reviewer.reduce` for that. -/
def Bound.audit (h : Bound S rs lb) (resolve : Reviewer S lb := fun _ _ _ => .unresolved) :
    List (String × Status) :=
  inspectRules resolve [] rs (by simpa using h)

private theorem inspect_names (review : Reviewer S lb) (before todo : List (Rule I))
    (valid : Bound S (todo ++ before) lb) :
    (inspectRules review before todo valid).map Prod.fst = todo.map Rule.name := by
  induction todo generalizing before with
  | nil => rfl
  | cons a tail ih => simp only [inspectRules,List.map_cons,ih]

theorem Bound.audit_names (h : Bound S rs lb) (review : Reviewer S lb) :
    (h.audit review).map Prod.fst = rs.map Rule.name := inspect_names review [] rs _

/-- Recheck the reviewer against each *current* remainder. An unresolved rule
blocks certification, not the diagnostic report. -/
def Reviewer.reduce (review : Reviewer S lb) (h : Bound S rs lb) : Option (Reduced S lb rs) :=
  minimize h fun a rest valid =>
    match review a rest valid with
    | .unresolved => none
    | .unnecessary proof => some (.drop proof)
    | .environmental _ _ proof => some (.drop (valid.drop a fun q ok _ => proof q ok))
    | .necessary proof => some (.keep (by
        obtain ⟨q,ok,allowed,cheap⟩ := proof
        exact ⟨q,ok,fun b hb ne => allowed b ((List.mem_cons.mp hb).resolve_left ne),cheap⟩))

end FormLang.BoundLedger

namespace FormLang.Claim

/-- A claim can include environmental and bridge assumptions, not just rules
on programs. Review by position so repeated names never authorize a proof. -/
inductive Review (c : Claim) (i : Fin c.ledger.length) where
  | unresolved
  | necessary (others : Ledger.Holds (c.ledger.eraseIdx i.val)) (counterexample : ¬ c.concl)
  | unnecessary (proof : Ledger.Holds (c.ledger.eraseIdx i.val) → c.concl)
  | environmental (source : String) (nonempty : source ≠ "") (proof : (c.ledger.get i).stmt)

def Review.status {c : Claim} {i : Fin c.ledger.length} : Review c i → BoundLedger.Status
  | .unresolved => .unresolved
  | .necessary _ _ => .necessary
  | .unnecessary _ => .unnecessary
  | .environmental source _ _ => .environmental source

/-- Untested assumptions, including foreign contracts, stay visible. -/
def audit (c : Claim) (review : ∀ i, Review c i := fun _ => .unresolved) :=
  (List.finRange c.ledger.length).map fun i => ((c.ledger.get i).name, (review i).status)

theorem audit_count (c : Claim) (review : ∀ i, Review c i) :
    (c.audit review).length = c.ledger.length := by simp [audit]

end FormLang.Claim
