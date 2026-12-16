import FormLang.Stage2.LogicFormulaGuestFrame

/-!
# What the live rows of a formula reader denote

A `Value` records the row equations for the *actual* guest addresses,
retaining source spellings rather than comparing truncated keyword keys.
This relation does not posit a preexisting AST or a fresh-node policy.
Both reused and newly allocated rows satisfy exactly the same equations.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb
open LogicSource (Bytes Scope Term ident)
open LogicLedger (Statement)
open Radix

inductive Value (addr : Names) (f : Table) (mode v : Nat) :
    (sc : Scope) → Term sc → Nat → Prop where
  | name {sc w p} : addr w ≠ 0 → Hit f 0 (addr w) 0 p →
      Value addr f mode v sc (.name (ident w)) p
  | ledger {sc ws p} : (∀ w ∈ ws, addr w ≠ 0) → LedgerValue addr f mode v ws p →
      Value addr f mode v sc (.ledger (ws.map ident)) p
  | pred {i w a p} : addr w ≠ 0 → Hit f 0 (addr w) 0 a → Hit f 4 a 0 p →
      Value addr f mode v (.bound i) (.extra (ident w)) p
  | all {i x a p} : addr i ≠ 0 → Value addr f mode v (.bound i) x a → Hit f 3 a 0 p →
      Value addr f mode v .outer (.extra x) p
  | imp {sc x y a b p} : Value addr f mode v sc x a → Value addr f mode v sc y b →
      Hit f 1 a b p → Value addr f mode v sc (.imp x y) p
  | conj {sc x y a b p} : Value addr f mode v sc x a → Value addr f mode v sc y b →
      Hit f 2 a b p → Value addr f mode v sc (.conj x y) p

/-- The last two induction instructions form `nil & (original -> cons)`.
All three witnesses are over the same spelling dictionary and final table. -/
inductive RootValue (addr : Names) (f : Table) (claim : Statement) : Option Nat → Nat → Prop where
  | direct {p} : Value addr f 0 0 .outer claim p → RootValue addr f claim none p
  | induction {w a b c q p} : addr w ≠ 0 →
      Value addr f 0 (addr w) .outer claim a →
      Value addr f 1 (addr w) .outer claim b →
      Value addr f 2 (addr w) .outer claim c →
      Hit f 1 a c q → Hit f 2 b q p → RootValue addr f claim (some (ident w)) p

/-- `universals` traverses *all* public tag-3 rows, not just occurrences
reached from the distinguished root. Every such row has a typed body. -/
structure Binders (addr : Names) (v : Nat) (f : Table) : Prop where
  body : ∀ {a b p}, Hit f 3 a b p → b = 0 ∧
    ∃ mode w x, Value addr f mode v (.bound w) x a

variable {addr : Names} {f g : Table} {mode v a b p : Nat} {s t : St}
  {sc : Scope} {x : Term sc} {ws : List Bytes}

theorem Value.grow (val : Value addr f mode v sc x p) (ext : Extends f g) :
    Value addr g mode v sc x p := by
  induction val with
  | name live row => exact .name live (row.grow ext)
  | ledger live value => exact .ledger live (value.grow ext)
  | pred live atom row => exact .pred live (atom.grow ext) (row.grow ext)
  | all live _ row ih => exact .all live ih (row.grow ext)
  | imp _ _ row lhs rhs => exact .imp lhs rhs (row.grow ext)
  | conj _ _ row lhs rhs => exact .conj lhs rhs (row.grow ext)

private theorem Base.row (base : Base addr f ws p) : ∃ tag a b, tag < 5 ∧ Hit f tag a b p := by
  cases base with
  | unit _ row | list _ row => exact ⟨_,_,_,by decide,row⟩

private theorem LedgerValue.row (val : LedgerValue addr f mode v ws p) :
    ∃ tag a b, tag < 5 ∧ Hit f tag a b p := by
  cases val with
  | empty base | keep _ _ base | drop _ _ base => exact base.row
  | prepend _ _ _ _ row => exact ⟨_,_,_,by decide,row⟩

theorem Value.row (val : Value addr f mode v sc x p) : ∃ tag a b, tag < 5 ∧ Hit f tag a b p := by
  cases val with
  | ledger _ l => exact l.row
  | name _ row | pred _ _ row | all _ _ row | imp _ _ row | conj _ _ row =>
    exact ⟨_,_,_,by decide,row⟩

theorem Value.root (val : Value addr f mode v sc x p) (inv : Inv addr s f) : Root addr s p := by
  obtain ⟨_,_,_,_,row⟩ := val.row
  exact row.root inv

theorem Value.bound (val : Value addr f mode v sc x p) (inv : Inv addr s f) : p < 1943216 := by
  obtain ⟨_,_,_,_,row⟩ := val.row
  exact row.bound inv

theorem Value.public (val : Value addr f mode v sc x p) (inv : Inv addr s f) : Public s p := by
  obtain ⟨_,_,_,small,row⟩ := val.row
  exact row.public inv small

theorem RootValue.public {claim ind} (val : RootValue addr f claim ind p) (inv : Inv addr s f) :
    Public s p := by
  cases val with
  | direct v => exact v.public inv
  | induction _ _ _ _ _ row => exact row.public inv (by decide)

theorem Binders.read (h : Binders addr v f) (inv : Inv addr s f) (row : Public s p)
    (tag : s.mem (p+524288) = 3) : s.mem (p+524290) = 0 ∧
      ∃ mode w x, Value addr f mode v (.bound w) x (s.mem (p+524289)) := by
  have ptr := inv.read (.inl row)
  rw [tag] at ptr
  have := inv.layout.range (.inl row)
  exact h.body (p := p) ⟨ptr,by omega⟩

theorem Binders.empty : Binders addr v (fun _ _ => 0) := by
  constructor
  intro a b p hit
  exact False.elim (hit.live hit.found.symm)

theorem Binders.stable (h : Binders addr v f) (ext : Extends f g)
    (same : ∀ a b, g a (8*b + 3) = f a (8*b + 3)) : Binders addr v g := by
  constructor
  intro a b p row
  obtain ⟨zero,m,w,x,val⟩ := h.body (a := a) (b := b) (p := p)
    ⟨(same a b).symm.trans row.found,row.live⟩
  exact ⟨zero,m,w,x,val.grow ext⟩

theorem Binders.other (h : Binders addr v f) (ret : Returns s t f g)
    (small : s.regs R.tag ≤ 5) (ne : s.regs R.tag ≠ 3) : Binders addr v g :=
  h.stable ret.extendsTable (returned_other ret small ne)

theorem Binders.insert (h : Binders addr v f) (ret : Returns s t f g) (tag : s.regs R.tag = 3)
    (zero : s.regs R.b = 0) {w body} (arg : Value addr f mode v (.bound w) body (s.regs R.a)) :
    Binders addr v g := by
  constructor
  intro a b p row
  by_cases eq : a = s.regs R.a ∧ 8*b + 3 = Radix.key s
  · obtain ⟨rfl,key⟩ := eq
    rw [Radix.key,tag,zero] at key
    exact ⟨by omega,mode,w,body,arg.grow ret.extendsTable⟩
  have same : g a (8*b + 3) = f a (8*b + 3) := by
    rcases ret.outcome with old | fresh
    · rw [old.1]
    rw [fresh.update,enter]
    split
    · rename_i yes
      exact ite_eq_right (fun key => eq ⟨yes,key⟩)
    · rfl
  obtain ⟨z,m,i,y,val⟩ := h.body (a := a) (b := b) (p := p) ⟨same.symm.trans row.found,row.live⟩
  exact ⟨z,m,i,y,val.grow ret.extendsTable⟩

end FormLang.Stage2.LogicParserGuest.Climb
