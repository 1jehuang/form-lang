import FormLang.Stage2.ProofLogicFootprint

/-! Local obligations and the size of the work list emitted by the actual
`children` function. Repeated child pointers count repeatedly, but only
one expansion of each parent is charged. -/
namespace FormLang.Stage2.ProofLogic
open LogicCheck

variable {w : Frame} {L : Labels} {p lo hi n : Nat} {f : Formula}

private theorem table_children {t k : Nat} {body : Body}
    (rows : ∀ i ∈ List.range k, (word w (t+i)).bind L = some (body.specialize (i+1)))
    (L' : Labels) :
    (∀ i ∈ List.range k, (word w (t+i)).bind L' = some (body.specialize (i+1))) ↔
      ∀ e ∈ (List.range k).filterMap (fun i =>
        (word w (t+i)).map fun q => (q,body.specialize (i+1))), L' e.1 = some e.2 := by
  constructor
  · intro labels e mem
    obtain ⟨i,hi,hit⟩ := List.mem_filterMap.mp mem
    obtain ⟨q,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    simpa [read] using labels i hi
  · intro labels i hi
    obtain ⟨q,read,_⟩ := Option.bind_eq_some_iff.mp (rows i hi)
    rw [read, Option.bind_some]
    exact labels (q,_) (List.mem_filterMap.mpr ⟨i,hi,by simp [read]⟩)

/-- Once the original label validates the shape, all remaining obligations
on any other labelling are exactly the pairs emitted by `children`. In
particular `filterMap` cannot lose any required row of a valid binder. -/
theorem nodeOK_iff_children (ok : nodeOK w L p f = true) (L' : Labels) :
    nodeOK w L' p f = true ↔ ∀ e ∈ children w p f, L' e.1 = some e.2 := by
  unfold nodeOK at ok
  split at ok <;> try contradiction
  · rename_i read
    simp [nodeOK, children, read]
  · rename_i read
    simp [nodeOK, children, read]
  · rename_i read
    simp [nodeOK, children, read]
  · rename_i read
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    simp only [nodeOK, children, read, Bool.and_eq_true, decide_eq_true_eq,
      ok.1, true_and, List.all_eq_true, Nat.min_eq_left ok.1]
    exact table_children ok.2 L'
  · rename_i read
    obtain ⟨rfl,_⟩ := of_decide_eq_true ok
    simp [nodeOK, children, read]

-- Charge a binary or indexed edge to its pointer field in the triple, and
-- a binder edge to its row cell. This is a proof device, not another walker.
private def slots (w : Frame) (e : Nat × Formula) : List Nat :=
  let start := match triple w e.1 with
    | some (3,t,_) => t
    | _ => e.1+1
  List.range' start (children w e.1 e.2).length

private theorem slot_cases {a : Nat} (ok : nodeOK w L p f = true) (mem : a ∈ slots w (p,f)) :
    (p+1 ≤ a ∧ a < p+3) ∨
    ∃ t k, triple w p = some (3,t,k) ∧ t ≤ a ∧ a < t+k := by
  unfold nodeOK at ok
  split at ok <;> try contradiction
  · rename_i read
    simp [slots, children, read] at mem
  · rename_i read
    left
    simpa [slots, children, read] using mem
  · rename_i read
    left
    simpa [slots, children, read] using mem
  · rename_i t k body read
    refine .inr ⟨t,k,read,?_⟩
    simp only [slots, children, read, List.mem_range'_1] at mem
    have bound := List.length_filterMap_le (fun i =>
      (word w (t+i)).map fun q => (q,body.specialize (i+1))) (List.range (min k w.length))
    rw [List.length_range] at bound
    omega
  · rename_i read
    left
    simp only [slots, children, read, List.mem_range'_1] at mem
    exact ⟨mem.1, Nat.lt_succ_of_lt mem.2⟩

private theorem slot_owner {q a : Nat} {g : Formula} (R : Represents w L)
    (fp : Footprint w L lo hi n) (left : L p = some f) (right : L q = some g)
    (x : a ∈ slots w (p,f)) (y : a ∈ slots w (q,g)) : p = q := by
  have hp := fp.node left
  have hq := fp.node right
  rcases slot_cases (R left) x with hx | ⟨t,k,read,hx⟩ <;>
    rcases slot_cases (R right) y with hy | ⟨u,m,other,hy⟩
  · omega
  · have := fp.table right other
    omega
  · have := fp.table left read
    omega
  · obtain ⟨rfl,_,_⟩ := fp.table left read
    obtain ⟨rfl,_,_⟩ := fp.table right other
    rcases Nat.lt_trichotomy p q with lt | eq | gt
    · have := fp.ordered left right read other lt
      omega
    · exact eq
    · have := fp.ordered right left other read gt
      omega

private theorem slots_nodup {c : Certificate} (R : Represents w L)
    (fp : Footprint w L lo hi n) (agree : ∀ e ∈ c, L e.1 = some e.2)
    (unique : (c.map Prod.fst).Nodup) : (c.flatMap (slots w)).Nodup := by
  induction c with
  | nil => exact .nil
  | cons e c ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.nodup_range' 1, ih (fun d hd => agree d (.tail e hd)) unique.2, ?_⟩
    rintro a x _ y rfl
    obtain ⟨d,hd,slot⟩ := List.mem_flatMap.mp y
    have eq := slot_owner R fp (agree e (.head _)) (agree d (.tail e hd)) x slot
    exact unique.1 (List.mem_map.mpr ⟨d,hd,eq.symm⟩)

/-- All edges emitted by expanding a set of correctly labelled, distinct
parent addresses fit outside the two frame header words. No disjointness
of the child addresses, or assumption about reachability, is needed. -/
theorem Footprint.edge_bound {c : Certificate} (fp : Footprint w L lo hi n)
    (R : Represents w L) (agree : ∀ e ∈ c, L e.1 = some e.2)
    (unique : (c.map Prod.fst).Nodup) :
    (c.flatMap fun e => children w e.1 e.2).length ≤ w.length - 2 := by
  have span : c.flatMap (slots w) ⊆ List.range' (base+2) (w.length-2) := by
    intro a mem
    obtain ⟨e,h,slot⟩ := List.mem_flatMap.mp mem
    have lab := agree e h
    have := fp.node lab
    have lower := fp.lower
    have upper := fp.upper
    rw [List.mem_range'_1]
    rcases slot_cases (R lab) slot with node | ⟨t,k,read,cell⟩
    · omega
    · have := fp.table lab read
      omega
  simpa only [List.length_flatMap, slots, List.length_range'] using
    (slots_nodup R fp agree unique).length_le_of_subset span

end FormLang.Stage2.ProofLogic
