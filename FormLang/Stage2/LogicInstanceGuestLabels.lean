import FormLang.Stage2.LogicInstanceGuestFrame

/-!
# Syntactic correspondence on the actual driver slice

Labels are obtained from finite readbacks and the fresh triples. Uniqueness
comes from address separation and the pre-erasure keys. The proof of
`nodeOK` for a binder reads *each* table entry, not a checker verdict or
an assumed relation between a table and its private body.
-/
namespace FormLang.Stage2.LogicParserGuest.Instances
open LogicCheck

noncomputable def marks (d : Plan) (core : St) : Labels := by
  classical
  exact fun p => if live : ∃ f, Mark d core p f then some live.choose else none

variable {d : Plan} {core s : St} {p q k a b i : Nat} {f : Formula} {body : Body}

theorem marked : marks d core p = some f ↔ Mark d core p f := by
  unfold marks
  split
  · rename_i live
    exact ⟨fun eq => Option.some.inj eq ▸ live.choose_spec,
      fun h => congrArg some (live.choose_spec.unique h)⟩
  · rename_i absent
    exact iff_of_false nofun (fun h => absent ⟨_,h⟩)

namespace Packing
variable (h : Packing d core s d.stop)
include h

private theorem original_triple (row : d.RowAt p) : triple (slice s) p = some (fields s.mem p) := by
  have lo : d.first ≤ p := row.1
  have hi : p+3 ≤ d.stop := row.2.1
  have := d.bounds
  have := h.low
  have := h.complete.lower
  exact slice_triple (by omega) (by omega)

private theorem read_old (orig : Original d.src p k a b) (ne : k ≠ 3) :
    triple (slice s) p = some (k,if k = 0 then 0 else a,b) := by
  have eq : d.tag p = k := congrArg Prod.fst orig.words
  have l : d.left p = a := congrArg (fun x => x.2.1) orig.words
  have r : d.right p = b := congrArg (fun x => x.2.2) orig.words
  rw [h.original_triple orig.row,h.original orig.row (.inr (by rwa [eq])),
    h.complete.rows orig.row,erased,eq,l,r]

private theorem read_copy (copy : Copy d core p k a b) : triple (slice s) p = some (k,a,b) := by
  have := copy.low
  have := copy.high
  have := d.bounds
  have := h.low
  rw [slice_triple (by omega) (by omega),
    fields_eq (m := core.mem) (fun j lo hi => h.copies j (by omega) (by omega)),copy.words]

theorem read_binder (row : d.RowAt p) (tag : d.tag p = 3) :
    triple (slice s) p = some (3,ptr s p,d.width) := by
  have chunk := h.chunk row tag
  rw [h.original_triple row,fields,chunk.tag,chunk.count]

theorem read_instance (orig : Original d.src p 3 a 0)
    (seen : Seen d.name d.src a (body.specialize 0)) (hi : i < d.width) :
    (word (slice s) (ptr s p+i)).bind (marks d core) = some (body.specialize (i+1)) := by
  have chunk := h.chunk orig.row (congrArg Prod.fst orig.words)
  have := h.complete.lower
  have := d.bounds
  have := chunk.low
  have := chunk.high
  have left : d.left p = a := congrArg (fun x => x.2.1) orig.words
  rw [slice_word (by omega) (by omega),chunk.entries i hi,left,Option.bind_some]
  exact marked.mpr (h.complete.entry orig seen hi)

private theorem binder_ok (orig : Original d.src p 3 a 0)
    (seen : Seen d.name d.src a (body.specialize 0)) :
    nodeOK (slice s) (marks d core) p (.all body) = true := by
  have tag : d.tag p = 3 := congrArg Prod.fst orig.words
  have chunk := h.chunk orig.row tag
  have := chunk.low
  have := chunk.high
  have := h.complete.lower
  have := d.bounds
  have span := h.span
  unfold base at span
  unfold nodeOK
  rw [h.read_binder orig.row tag]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (by omega),List.all_eq_true.mpr ?_⟩
  intro j hj
  exact decide_eq_true (h.read_instance orig seen (List.mem_range.mp hj))

private theorem old_ok (seen : Seen d.name d.src p f) : nodeOK (slice s) (marks d core) p f = true := by
  cases seen with
  | atom orig => unfold nodeOK; rw [h.read_old orig (by decide)]; rfl
  | pred orig atom =>
    unfold nodeOK
    rw [h.read_old orig (by decide)]
    exact decide_eq_true ⟨rfl,marked.mpr (.original atom)⟩
  | imp orig lhs rhs | conj orig lhs rhs =>
    unfold nodeOK
    rw [h.read_old orig (by decide)]
    exact decide_eq_true ⟨marked.mpr (.original lhs),marked.mpr (.original rhs)⟩
  | all orig sub => exact h.binder_ok orig sub

theorem represents : Represents (slice s) (marks d core) := by
  intro p f lab
  cases marked.mp lab with
  | original seen => exact h.old_ok seen
  | pred copy atom =>
    unfold nodeOK
    rw [h.read_copy copy]
    exact decide_eq_true ⟨rfl,marked.mpr (.original atom)⟩
  | imp copy lhs rhs | conj copy lhs rhs =>
    unfold nodeOK
    rw [h.read_copy copy]
    exact decide_eq_true ⟨marked.mpr lhs,marked.mpr rhs⟩

private theorem identify (lab : marks d core p = some f) (read : triple (slice s) p = some (3,a,k)) :
    d.RowAt p ∧ d.tag p = 3 ∧ a = ptr s p ∧ k = d.width := by
  cases marked.mp lab with
  | original seen =>
    have row := seen.row
    by_cases tag : d.tag p = 3
    · have same := Option.some.inj (read.symm.trans (h.read_binder row tag))
      exact ⟨row,tag,by simpa using same⟩
    rw [h.original_triple row,h.original row (.inr tag),h.complete.rows row] at read
    exact False.elim (tag (congrArg Prod.fst (Option.some.inj read)))
  | pred copy _ | imp copy _ _ | conj copy _ _ => simp [h.read_copy copy] at read

theorem footprint : ProofLogic.Footprint (slice s) (marks d core) d.first (core.regs R.out) d.width := by
  refine ⟨d.bounds.1,by rw [h.span]; exact h.low,fun lab => (marked.mp lab).row h.complete.lower,?_,?_⟩
  · intro p f t k lab read
    obtain ⟨row,tag,rfl,rfl⟩ := h.identify lab read
    have chunk := h.chunk row tag
    rw [h.span]; exact ⟨rfl,chunk.low,chunk.high⟩
  · intro p q f g t u k lhs rhs read₁ read₂ lt
    obtain ⟨rp,tp,rfl,rfl⟩ := h.identify lhs read₁
    obtain ⟨rq,tq,rfl,_⟩ := h.identify rhs read₂
    have hi : q+3 ≤ d.stop := rq.2.1
    exact h.ordered rp rq lt (by omega) tp tq

theorem entry (root : Seen d.name d.src (d.src.regs R.node) f) :
    (slice s)[1]?.bind (marks d core) = some f := by
  rw [h.rootWord,Option.bind_some]
  exact marked.mpr (.original root)

end Packing
end FormLang.Stage2.LogicParserGuest.Instances
