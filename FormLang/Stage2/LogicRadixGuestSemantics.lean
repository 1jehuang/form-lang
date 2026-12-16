import FormLang.Stage2.LogicRadixGuest
import FormLang.Stage2.LogicInstanceGuestCore

/-!
# Semantic stability of successful logical interning

Use the actual pre-erasure DAG decoder of the instance-table pass. For
arbitrary atom interpretation, every previous decoding remains true at
its old pointer. The converse uniqueness of *pointers* needs atom labels
which distinguish keys, for example the identity. It does not hold for an
arbitrary constant interpretation, even though the physical interner is
canonical. The private list arena participates in `total` but not `Seen`.
-/
namespace FormLang.Stage2.LogicParserGuest.Radix
open Instances LogicCheck

/-- Inputs at the single call boundary, typed by what already exists.
In particular, the universal case supplies a decoded body at the incoming
operand, not a decoding of the result. -/
inductive Build (addr : Names) (e : Nat → Nat) (s : St) : Nat → Nat → Nat → Formula → Prop where
  | atom {a} : Root addr s a → Build addr e s 0 a 0 (.atom (e a))
  | pred {a x} : Seen e s a (.atom x) → Build addr e s 4 a 0 (.indexed x 0)
  | imp {a b x y} : Seen e s a x → Seen e s b y → Build addr e s 1 a b (.imp x y)
  | conj {a b x y} : Seen e s a x → Seen e s b y → Build addr e s 2 a b (.conj x y)
  | all {a body} : Seen e s a (Body.specialize 0 body) → Build addr e s 3 a 0 (.all body)

variable {s t u : St} {addr : Names} {f g : Table} {e : Nat → Nat} {x y : Formula}
  {tag a b p q : Nat}

private theorem pointer (inv : Inv addr s f) (row : Original s p tag a b) : f a (8*b+tag) = p := by
  have r := inv.read (.inl row.row)
  have h := row.words
  simp only [fields,Prod.mk.injEq] at h
  rwa [h.1,h.2.1,h.2.2] at r

private theorem oldRow (ret : Returns s t f g) (inv : Inv addr s f) (row : Original s p tag a b) :
    Original t p tag a b := by
  have rng := inv.layout.range (.inl row.row)
  have hi := row.row.2.1
  have grow : s.regs R.out ≤ t.regs R.out := by
    rcases ret.outcome with old | fresh
    · exact Nat.le_of_eq old.2.2.1.symm
    · have := fresh.counts; split at this <;> omega
  refine ⟨?_,?_⟩
  · unfold Public; rw [ret.first]; exact ⟨row.row.1,Nat.le_trans hi grow,row.row.2.2⟩
  · unfold fields
    rw [ret.frame (p+524288) (by omega) (.inl (by omega)),
      ret.frame (p+524289) (by omega) (.inl (by omega)),
      ret.frame (p+524290) (by omega) (.inl (by omega))]
    exact row.words

/-- Includes all previous parents and descendants, even if this call
creates a branch above the old root. -/
theorem Returns.seen (ret : Returns s t f g) (inv : Inv addr s f) (val : Seen e s p x) :
    Seen e t p x := by
  induction val with
  | atom r => exact .atom (oldRow ret inv r)
  | pred r _ ih => exact .pred (oldRow ret inv r) ih
  | imp r _ _ l h => exact .imp (oldRow ret inv r) l h
  | conj r _ _ l h => exact .conj (oldRow ret inv r) l h
  | all r _ ih => exact .all (oldRow ret inv r) ih

private theorem Build.admits (args : Build addr e s tag a b x) (inv : Inv addr s f) :
    Root addr s a ∧ tag < 5 ∧ b < 1943216 := by
  cases args with
  | atom root => exact ⟨root,by decide,by decide⟩
  | pred arg | all arg => exact ⟨.formula arg.row,by decide,by decide⟩
  | imp l r | conj l r =>
    exact ⟨.formula l.row,by decide,by have := inv.layout.range (.inl r.row); omega⟩

private theorem Build.decode (args : Build addr e s tag a b x) (inv : Inv addr s f)
    (ret : Returns s t f g) (row : Original t p tag a b) : Seen e t p x := by
  cases args with
  | atom => exact .atom row
  | pred arg => exact .pred row (ret.seen inv arg)
  | imp l r => exact .imp row (ret.seen inv l) (ret.seen inv r)
  | conj l r => exact .conj row (ret.seen inv l) (ret.seen inv r)
  | all arg => exact .all row (ret.seen inv arg)

theorem Returns.decode (ret : Returns s t f g) (inv : Inv addr s f) (post : Inv addr t g)
    (args : Build addr e s (s.regs R.tag) (s.regs R.a) (s.regs R.b) x) :
    Seen e t (t.regs R.node) x :=
  args.decode inv ret (Original.hit post ⟨ret.found,ret.live⟩ (args.admits inv).2.1)

/-- Every successful typed call produces the claimed formula. Earlier
formula meanings are preserved, even under non-injective interpretations. -/
theorem intern_semantic (inv : Inv addr s f)
    (args : Build addr e s (s.regs R.tag) (s.regs R.a) (s.regs R.b) x) (ok : Success B.intern s u) :
    ∃ t g, Run B.intern s B.result t ∧ Success B.result t u ∧ Inv addr t g ∧ Returns s t f g ∧
      Seen e t (t.regs R.node) x ∧ ∀ {p y}, Seen e s p y → Seen e t p y := by
  obtain ⟨root,small,bound⟩ := args.admits inv
  obtain ⟨t,g,path,tail,post,ret⟩ := intern inv root (Nat.le_of_lt small) bound ok
  exact ⟨t,g,path,tail,post,ret,ret.decode inv post args,fun val => ret.seen inv val⟩

private theorem sameRow {a' b' : Nat} (inv : Inv addr s f) (l : Original s p tag a b)
    (r : Original s q tag a' b') (left : a = a') (right : b = b') : p = q := by
  rw [← pointer inv l,← pointer inv r,left,right]

private theorem samePointer (inv : Inv addr s f) (faithful : ∀ {i j}, e i = e j → i = j)
    (left : Seen e s p x) (right : Seen e s q y) (eq : x = y) : p = q := by
  induction left generalizing q y with
  | atom l =>
    cases right <;> try contradiction
    exact sameRow inv l (by assumption) (faithful (Formula.atom.inj eq)) rfl
  | pred l _ ih =>
    cases right <;> try contradiction
    rename_i val r
    exact sameRow inv l r (ih val (congrArg Formula.atom (Formula.indexed.inj eq).1)) rfl
  | imp l _ _ lhs rhs =>
    cases right <;> try contradiction
    rename_i a b r
    exact sameRow inv l r (lhs a (Formula.imp.inj eq).1) (rhs b (Formula.imp.inj eq).2)
  | conj l _ _ lhs rhs =>
    cases right <;> try contradiction
    rename_i a b r
    exact sameRow inv l r (lhs a (Formula.conj.inj eq).1) (rhs b (Formula.conj.inj eq).2)
  | all l _ ih =>
    cases right <;> try contradiction
    rename_i val r
    exact sameRow inv l r (ih val (congrArg (Body.specialize 0) (Formula.all.inj eq))) rfl

/-- Equal formula syntax means equal live pointers provided that different
atom keys are not intentionally collapsed by the decoder. -/
theorem Inv.canonical_seen (inv : Inv addr s f) (faithful : ∀ {i j}, e i = e j → i = j)
    (left : Seen e s p x) (right : Seen e s q y) : p = q ↔ x = y :=
  ⟨fun eq => left.unique (eq.symm ▸ right),samePointer inv faithful left right⟩

private theorem Build.locate (args : Build addr e s tag a b x) (inv : Inv addr s f)
    (faithful : ∀ {i j}, e i = e j → i = j) (seen : Seen e s p y) (eq : x = y) :
    f a (8*b+tag) = p := by
  cases args with
  | atom =>
    cases seen <;> try contradiction
    rename_i r
    rw [faithful (Formula.atom.inj eq)]; exact pointer inv r
  | pred arg =>
    cases seen <;> try contradiction
    rename_i val r
    rw [samePointer inv faithful arg val (congrArg Formula.atom (Formula.indexed.inj eq).1)]
    exact pointer inv r
  | imp l h =>
    cases seen <;> try contradiction
    rename_i u v r
    rw [samePointer inv faithful l u (Formula.imp.inj eq).1,
      samePointer inv faithful h v (Formula.imp.inj eq).2]
    exact pointer inv r
  | conj l h =>
    cases seen <;> try contradiction
    rename_i u v r
    rw [samePointer inv faithful l u (Formula.conj.inj eq).1,
      samePointer inv faithful h v (Formula.conj.inj eq).2]
    exact pointer inv r
  | all arg =>
    cases seen <;> try contradiction
    rename_i val r
    rw [samePointer inv faithful arg val (congrArg (Body.specialize 0) (Formula.all.inj eq))]
    exact pointer inv r

/-- An equal, already decoded subformula reaches `result` at that exact
pointer, without a free-space premise or a success hypothesis. -/
theorem reuse_semantic (inv : Inv addr s f) (faithful : ∀ {i j}, e i = e j → i = j)
    (args : Build addr e s (s.regs R.tag) (s.regs R.a) (s.regs R.b) x) (seen : Seen e s p x) :
    ∃ t, Run B.intern s B.result t ∧ Inv addr t f ∧ Returns s t f f ∧
      t.regs R.node = p ∧ t.mem = s.mem := by
  have ptr : f (s.regs R.a) (key s) = p := args.locate inv faithful seen rfl
  obtain ⟨_,tag,bound⟩ := args.admits inv
  have live : f (s.regs R.a) (key s) ≠ 0 := by
    rw [ptr]; have := inv.layout.range (.inl seen.row); omega
  obtain ⟨t,path,post,ret,eq,mem⟩ := reuse_run inv (Nat.le_of_lt tag) bound live
  exact ⟨t,path,post,ret,eq.trans ptr,mem⟩

end FormLang.Stage2.LogicParserGuest.Radix
