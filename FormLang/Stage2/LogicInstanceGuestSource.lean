import FormLang.Stage2.LogicInstanceGuestKeys
import FormLang.Stage2.ProofLogic

/-!
# The actual formula reader's `Value` to original row syntax

All three passes share one physical dictionary and one symbolic key pool.
We use the pass and typed body witnesses produced at `parsed`, including
for public binder rows not selected by the final goal. There is no premise
identifying the goal by looking at the erased output.
-/
namespace FormLang.Stage2.LogicParserGuest.Instances
open Radix LogicCheck LogicLedger
open LogicSource (Bytes Scope Term ident)

private def lowerBody (ks : List Key) (m : Pass) (x : Binder) : Body :=
  x.lower bodyOps ks m (fun p => .pred (intern ks (.user p)))

private def extra (ks : List Key) (m : Pass) : (sc : Scope) → sc.arg → Formula
  | .outer => fun x => .all (lowerBody ks m x)
  | .bound _ => fun p => .indexed (intern ks (.user p)) 0

private def lower (ks : List Key) (m : Pass) (sc : Scope) (x : Term sc) : Formula :=
  x.lower formulaOps ks m (extra ks m sc)

private theorem base_specialize (ks : List Key) (xs : List Nat) :
    formulaOps.base ks xs = (bodyOps.base ks xs).specialize 0 := by cases xs <;> rfl

private theorem ledger_specialize (ks : List Key) (m : Pass) (xs : List Nat) :
    formulaOps.expand ks m xs = (bodyOps.expand ks m xs).specialize 0 := by
  cases m <;> cases xs <;> simp only [Ops.expand] <;> try exact base_specialize _ _
  all_goals split <;> first | rfl | exact base_specialize _ _

private theorem bound_eq (ks : List Key) (m : Pass) (w : Bytes) (x : Term (.bound w)) :
    lower ks m (.bound w) x = (lowerBody ks m x).specialize 0 := by
  change Expr.lower (α := Nat) formulaOps ks m (fun p => .indexed (intern ks (.user p)) 0) x =
    (lowerBody ks m x).specialize 0
  unfold lowerBody
  change Binder at x
  induction x with
  | name | extra => rfl
  | ledger xs => exact ledger_specialize _ _ xs
  | imp _ _ left right | conj _ _ left right =>
    rw [Expr.lower,left,right,Expr.lower]; rfl

variable {addr : Names} {f : Table} {s : St} {initial : RAM} {p mode v : Nat}
  {ks : List Key} {e : Nat → Nat} {m : Pass} {sc : Scope} {x : Term sc}
  {claim : Statement} {ind : Option Nat}

private theorem lower_value (inv : Inv addr s f) (num : Numbering addr f ks e)
    (pass : Mode addr mode v m) (value : Climb.Value addr f mode v sc x p) :
    Seen e s p (lower ks m sc x) := by
  induction value with
  | name live hit =>
    have val := Seen.atom (e := e) (Original.hit inv hit (by decide))
    rw [num.user live] at val
    exact val
  | ledger live val => exact ledger_value inv num pass live val
  | pred live atom hit =>
    have val := Seen.atom (e := e) (Original.hit inv atom (by decide))
    rw [num.user live] at val
    exact .pred (.hit inv hit (by decide)) val
  | all _ _ hit ih =>
    rw [bound_eq] at ih
    exact .all (.hit inv hit (by decide)) ih
  | imp _ _ hit l r => exact .imp (.hit inv hit (by decide)) l r
  | conj _ _ hit l r => exact .conj (.hit inv hit (by decide)) l r

/-- The original goal, or the nil and step obligations in the precise
order emitted by the two joins, is read from the original interner. -/
theorem source_root (inv : Inv addr s f) (dict : Dictionary initial addr)
    (num : Numbering addr f (keys claim) e) (root : Climb.RootValue addr f claim ind p) :
    Seen e s p (ProofLogic.goalOf claim ind) := by
  cases root with
  | direct value => exact lower_value inv num .original value
  | induction live orig nil cons imp conj =>
    exact .conj (.hit inv conj (by decide)) (lower_value inv num (.nil dict live) nil)
      (.imp (.hit inv imp (by decide)) (lower_value inv num .original orig)
        (lower_value inv num (.cons dict live) cons))

theorem source_binders (inv : Inv addr s f) (dict : Dictionary initial addr)
    (num : Numbering addr f ks e) (binders : Climb.Binders addr v f)
    (row : Public s p) (tag : s.mem (p+524288) = 3) : ∃ b, Seen e s p (.all b) := by
  obtain ⟨zero,mode,w,x,val⟩ := binders.read inv row tag
  obtain ⟨m,pass⟩ := Mode.exists_pass dict mode v
  have sub := lower_value inv num pass val
  rw [bound_eq] at sub
  exact ⟨_,.all ⟨row,by rw [fields,tag,zero]⟩ sub⟩

/-- This conversion needs no script or checker information. -/
theorem plan_of_output (inv : Inv addr s f) (dict : Dictionary initial addr)
    (binders : Climb.Binders addr v f) (root : Climb.RootValue addr f claim ind (s.regs R.node)) :
    ∃ d : Plan, d.src = s ∧ Seen d.name d.src (d.src.regs R.node) (ProofLogic.goalOf claim ind) := by
  obtain ⟨e,num⟩ := numbering inv dict (keys claim)
  exact ⟨⟨s,e,inv.layout,inv.pending,root.public inv,small_fields inv,
    source_binders inv dict num binders⟩,rfl,source_root inv dict num root⟩

end FormLang.Stage2.LogicParserGuest.Instances
