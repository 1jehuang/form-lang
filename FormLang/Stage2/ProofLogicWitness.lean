import FormLang.Stage2.ProofLogicWitnessBound

/-! Completeness of the deterministic certificate reconstruction. The
representation and footprint are hypotheses about the published frame,
not checks on the result of the walk. A successful stack run and closure
of the goal are needed only for the final `verify` theorem. -/
namespace FormLang.Stage2.ProofLogic
open LogicCheck

variable {w : Frame} {L : Labels} {p lo hi n fuel : Nat} {f : Formula}
  {todo done c : Certificate}

private theorem mem_of_label (hit : labels c p = some f) : (p,f) ∈ c := by
  obtain ⟨pre,post,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
  simp

private theorem seen_iff : (c.lookup p).isSome = true ↔ p ∈ c.map Prod.fst := by
  simp only [List.lookup_isSome_iff, beq_iff_eq, List.mem_map]
  constructor <;> rintro ⟨e,h,eq⟩ <;> exact ⟨e,h,eq.symm⟩

private theorem labels_seen (agree : ∀ e ∈ c, L e.1 = some e.2)
    (seen : (c.lookup p).isSome = true) : labels c p = L p := by
  obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp seen
  exact hit.trans (agree _ (mem_of_label hit)).symm

-- The old entries need not be closed under `children`. The suffix of the
-- walk must provide every child of every node that it itself adds.
private structure Finished (w : Frame) (L : Labels) (fuel : Nat)
    (todo done c : Certificate) : Prop where
  agree : ∀ e ∈ c, L e.1 = some e.2
  unique : (c.map Prod.fst).Nodup
  old : done ⊆ c
  covers : todo ⊆ c
  expanded : ∀ e ∈ c, e ∈ done ∨ children w e.1 e.2 ⊆ c
  stable : ∀ extra, collect w (extra + fuel) todo done = c

private theorem finish_nil (old : ∀ e ∈ done, L e.1 = some e.2)
    (unique : (done.map Prod.fst).Nodup) :
    Finished w L fuel [] done (collect w fuel [] done) := by
  rw [collect]
  exact ⟨old,unique,List.Subset.refl _,List.nil_subset _,fun _ h => .inl h,
    fun _ => by rw [collect]⟩

/-- Consuming a pending entry costs one step. Expanding a new address
increases the pending length by exactly the number of newly charged
edges. Thus at zero fuel even a single pending entry would violate the
frame bound. Duplicate addresses still cost their full pop step. -/
private theorem finish (R : Represents w L) (fp : Footprint w L lo hi n)
    (pending : ∀ e ∈ todo, L e.1 = some e.2)
    (old : ∀ e ∈ done, L e.1 = some e.2) (unique : (done.map Prod.fst).Nodup)
    (budget : todo.length + (w.length - 2) ≤
      fuel + (done.flatMap fun e => children w e.1 e.2).length) :
    Finished w L fuel todo done (collect w fuel todo done) := by
  induction fuel generalizing todo done with
  | zero =>
    have := fp.edge_bound R old unique
    have nil := List.eq_nil_of_length_eq_zero (l := todo) (by omega)
    subst todo
    exact finish_nil old unique
  | succ fuel ih =>
    cases todo with
    | nil => exact finish_nil old unique
    | cons e rest =>
      obtain ⟨p,f⟩ := e
      obtain ⟨lab,tail⟩ := List.forall_mem_cons.mp pending
      rw [List.length_cons] at budget
      rw [collect]
      split
      · rename_i seen
        have mem := mem_of_label ((labels_seen old seen).trans lab)
        have next := ih tail old unique (by omega)
        refine ⟨next.agree,next.unique,next.old,List.cons_subset.mpr ⟨next.old mem,next.covers⟩,
          next.expanded,?_⟩
        intro extra
        rw [Nat.add_succ, collect, ite_eq_left seen]
        exact next.stable extra
      · rename_i fresh
        have kids := (nodeOK_iff_children (R lab) L).mp (R lab)
        have next := ih (todo := children w p f ++ rest) (done := (p,f) :: done)
          (List.forall_mem_append.mpr ⟨kids,tail⟩) (List.forall_mem_cons.mpr ⟨lab,old⟩)
          (List.nodup_cons.mpr ⟨fun h => fresh (seen_iff.mpr h),unique⟩)
          (by simp only [List.length_append, List.flatMap_cons]; omega)
        obtain ⟨here,kept⟩ := List.cons_subset.mp next.old
        obtain ⟨pushed,later⟩ := List.append_subset.mp next.covers
        refine ⟨next.agree,next.unique,kept,List.cons_subset.mpr ⟨here,later⟩,?_,?_⟩
        · intro e h
          rcases next.expanded e h with prev | closed
          · rcases List.mem_cons.mp prev with rfl | prev
            · exact .inr pushed
            · exact .inl prev
          · exact .inr closed
        · intro extra
          rw [Nat.add_succ, collect, ite_eq_right fresh]
          exact next.stable extra

/-- The production budget suffices. All visited nodes have their expected
labels and all required children are visited, even with shared nodes and
empty tables. Extra fuel cannot change the certificate or its order. -/
theorem collect_complete (R : Represents w L) (lab : L p = some f)
    (fp : Footprint w L lo hi n) :
    let c := collect w w.length [(p,f)] []
    (p,f) ∈ c ∧ (c.map Prod.fst).Nodup ∧ (∀ e ∈ c, L e.1 = some e.2) ∧
      (∀ e ∈ c, children w e.1 e.2 ⊆ c) ∧
      ∀ extra, collect w (w.length + extra) [(p,f)] [] = c := by
  have walk := finish R fp (todo := [(p,f)]) (done := []) (fuel := w.length)
    (by simp [lab]) (by simp) .nil (by
      have := fp.node lab
      have lower := fp.lower
      have upper := fp.upper
      simp only [List.length_cons, List.length_nil, List.flatMap_nil]
      omega)
  refine ⟨walk.covers (.head _),walk.unique,walk.agree,?_,?_⟩
  · intro e h
    exact (walk.expanded e h).resolve_left List.not_mem_nil
  · intro extra
    rw [Nat.add_comm]
    exact walk.stable extra

/-- Recovery needs no prior verdict. Unreachable labels of `L` may be
omitted, but the published root and every node required from it survive.
The final conjunct checks the actual list, not just successful lookups. -/
theorem witness_complete (R : Represents w L) (root : w[1]?.bind L = some f)
    (fp : Footprint w L lo hi n) :
    let c := witness w (some f)
    Represents w (labels c) ∧ w[1]?.bind (labels c) = some f ∧
      ∀ e ∈ c, nodeOK w (labels c) e.1 e.2 = true := by
  obtain ⟨p,addr,lab⟩ := Option.bind_eq_some_iff.mp root
  let c := collect w w.length [(p,f)] []
  obtain ⟨here,_,agree,expanded,_⟩ := collect_complete R lab fp
  have lookup : ∀ e ∈ c, labels c e.1 = some e.2 := by
    intro e h
    have seen := seen_iff.mpr (List.mem_map.mpr ⟨e,h,rfl⟩ : e.1 ∈ c.map Prod.fst)
    exact (labels_seen agree seen).trans (agree e h)
  have nodes : ∀ e ∈ c, nodeOK w (labels c) e.1 e.2 = true := by
    intro e h
    apply (nodeOK_iff_children (R (agree e h)) (labels c)).mpr
    exact fun child mem => lookup child (expanded e h mem)
  simp only [witness, addr, Option.bind_some]
  exact ⟨fun ⦃_ _⦄ hit => nodes _ (mem_of_label hit),lookup _ here,nodes⟩

/-- A closed goal and a successful stack run suffice for the actual
verifier once representation, root and frame geometry are established. -/
theorem witness_verify (R : Represents w L) (root : w[1]?.bind L = some f)
    (fp : Footprint w L lo hi n) (closed : f.level = 0) (ok : LogicCheck.check w = true) :
    verify w (witness w (some f)) f = true := by
  obtain ⟨_,hit,nodes⟩ := witness_complete R root fp
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨closed,hit⟩,fun ⟨_,_⟩ h => nodes _ h⟩,ok⟩

end FormLang.Stage2.ProofLogic
