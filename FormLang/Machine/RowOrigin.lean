import FormLang.Machine.Resolve

namespace FormLang.Machine.RowOrigin
open Proc

def expand : Line → List Line
  | .mark _ => []
  | .call n vs (some i) => [.call n vs (some i), .plain (.capture i)]
  | x => [x]

def rows (d : Definition) : List (String × Line) :=
  (.plain (.enter d.arity d.slots) :: d.body.flatMap expand).map (d.name, ·)

def address (bs : List Pending) (prev : Nat) :=
  match bs with
  | [] => prev
  | b :: _ => b.pc

abbrev Label := (String × String) × Nat

def marks (owner : String) : List Line → List Pending → Nat → List Label
  | [], _, _ => []
  | x :: xs, bs, prev =>
    match x with
    | .mark n => ((owner,n),address bs prev) :: marks owner xs bs prev
    | _ =>
      let k := (expand x).length
      marks owner xs (bs.drop k) (addressAfter bs k)
where
  addressAfter (bs : List Pending) (k : Nat) := (bs[k-1]?.map Pending.fall).getD 0

def entries : List Definition → List Pending → List Proc.Symbol
  | [], _ => []
  | d :: ds, bs => (d.name,d.arity,address bs 0) :: entries ds (bs.drop (rows d).length)

def labels : List Definition → List Pending → List Label
  | [], _ => []
  | d :: ds, bs => marks d.name d.body bs.tail ((bs.head?.map Pending.fall).getD 0) ++
      labels ds (bs.drop (rows d).length)

def accept (ds : List Definition) (external : List Proc.Symbol) (l : Layout)
    (bs : List Pending) : Bool :=
  bs.map (fun b => (b.owner,b.line)) == ds.flatMap rows &&
  l.names == (entries ds bs).reverse ++ external &&
  l.labels == (labels ds bs).reverse &&
  decide (l.names.map Prod.fst).Nodup && decide (l.labels.map Prod.fst).Nodup

private theorem lookup_mem {K V : Type} [BEq K] [LawfulBEq K] {xs : List (K × V)}
    (nd : (xs.map Prod.fst).Nodup) {k v} (h : (k,v) ∈ xs) : xs.lookup k = some v := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h with e | m
    · subst a; simp [List.lookup]
    · have ne : a.1 ≠ k := fun e => nd.1 (List.mem_map.mpr ⟨_,m,e.symm⟩)
      simp [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm ne), ih nd.2 m]

structure Aligned (ds : List Definition) (external : List Proc.Symbol) (l : Layout)
    (bs : List Pending) : Prop where
  order : bs.map (fun b => (b.owner,b.line)) = ds.flatMap rows
  names : l.names = (entries ds bs).reverse ++ external
  sites : l.labels = (labels ds bs).reverse
  unique : (l.names.map Prod.fst).Nodup
  uniqueLabels : (l.labels.map Prod.fst).Nodup

variable {ds : List Definition} {external : List Proc.Symbol} {l : Layout} {bs : List Pending}

theorem sound (h : accept ds external l bs = true) : Aligned ds external l bs := by
  simp only [accept, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem Aligned.raw (h : Aligned ds external l bs) {n a p}
    (m : (n,a,p) ∈ external) : l.names.lookup n = some (a,p) := by
  apply lookup_mem h.unique
  rw [h.names]
  exact List.mem_append_right _ m

private theorem suffix (pre : List Definition) (d : Definition) (post : List Definition)
    (bs : List Pending) :
    let rest := bs.drop (pre.flatMap rows).length
    (d.name,d.arity,address rest 0) ∈ entries (pre ++ d :: post) bs ∧
    ∀ t ∈ marks d.name d.body rest.tail ((rest.head?.map Pending.fall).getD 0),
      t ∈ labels (pre ++ d :: post) bs := by
  induction pre generalizing bs with
  | nil => simp [entries, labels]; grind
  | cons a pre ih =>
    simp only [List.cons_append, List.flatMap_cons, List.length_append, ← List.drop_drop,
      entries, labels]
    exact ⟨List.mem_cons_of_mem _ (ih _).1, fun t m => List.mem_append_right _ ((ih _).2 t m)⟩

theorem Aligned.ordinary (h : Aligned ds external l bs) {pre d post}
    (split : ds = pre ++ d :: post) :
    ∃ b tail, bs.drop (pre.flatMap rows).length = b :: tail ∧
      (b.owner,b.line) = (d.name, .plain (.enter d.arity d.slots)) ∧
      l.names.lookup d.name = some (d.arity,b.pc) ∧
      ∀ k p, (k,p) ∈ marks d.name d.body tail b.fall → l.labels.lookup k = some p := by
  subst ds
  have ord := congrArg (List.drop (pre.flatMap rows).length) h.order
  rw [← List.map_drop, List.flatMap_append, List.drop_left, List.flatMap_cons] at ord
  have s := suffix pre d post bs
  dsimp only at s
  cases e : bs.drop (pre.flatMap rows).length with
  | nil => rw [e] at ord; simp [rows] at ord
  | cons b tail =>
    rw [e] at s ord
    refine ⟨b,tail,rfl,?_,lookup_mem h.unique ?_,fun k p m => lookup_mem h.uniqueLabels ?_⟩
    · exact (List.cons.inj ord).1
    · rw [h.names]; exact List.mem_append_left _ (List.mem_reverse.mpr s.1)
    · rw [h.sites]; exact List.mem_reverse.mpr (s.2 _ m)

end FormLang.Machine.RowOrigin
