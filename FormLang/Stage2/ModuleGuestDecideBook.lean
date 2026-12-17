import FormLang.Stage2.ModuleGuestBudget
import FormLang.Stage2.ModuleGuestDecideWireJob

/-! Facts accumulated by successful rows of `module.form`. The source supplies
the initial program length. Neither a full parse nor a plan is assumed. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource
open ProofDriver (wire wire_cons)

structure RowBook (src : Source) (xs : List Bound) : Prop where
  parsed : ∀ d ∈ xs.map Bound.decl, read d.line = some d
  clean : ∀ d ∈ xs.map Bound.decl, ∀ c ∈ d.line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127
  unique : ((xs.map Bound.decl).map Decl.name).Nodup
  scope : Scoped [] (xs.map Bound.decl) xs
  room : headroom (src.program.length + 2) xs = true
  cap : ∀ x ∈ xs, ∀ l, x.decl.rule = .logic l → (l.payload x.premises).length ≤ 262144

namespace RowBook
variable {src : Source} {xs : List Bound} {x : Bound}

theorem nil : RowBook src [] :=
  ⟨by simp,by simp,by simp,.nil _,rfl,by simp⟩

private theorem scope_snoc {prior ds : List Decl} (ok : Scoped prior ds xs)
    (last : Resolved (ds.reverse ++ prior) x.decl.rule x.premises) :
    Scoped prior (ds ++ [x.decl]) (xs ++ [x]) := by
  induction ok with
  | nil => exact .cons last (.nil _)
  | cons head _ ih => exact .cons head (ih (by simpa using last))

/-- The preliminary size check uses the original line, but the cursor
advances by the actual wire length of each emitted job. -/
private theorem room_append {ys : List Bound} (n : Nat) (ok : headroom n xs = true)
    (more : headroom (n + (wire (xs.filterMap Bound.special)).length) ys = true) :
    headroom n (xs ++ ys) = true := by
  induction xs generalizing n with
  | nil => simpa using more
  | cons y xs ih =>
    rw [List.cons_append,headroom]
    rw [headroom] at ok
    rw [List.filterMap_cons] at more
    cases hit : y.special <;> rw [hit] at ok more
    · exact ih n ok more
    · obtain ⟨check,tail⟩ := Bool.and_eq_true_iff.mp ok
      refine Bool.and_eq_true_iff.mpr ⟨check,ih _ tail ?_⟩
      simp only [wire_cons,List.length_append,List.length_cons] at more
      apply Eq.trans _ more
      apply congrArg (headroom · ys)
      omega

private theorem payload_cap (row : RowSpec src xs x) (l : Logic) (rule : x.decl.rule = .logic l) :
    (l.payload x.premises).length ≤ 262144 := by
  have valid := row.valid ⟨4,[x.decl.name],l.payload x.premises⟩ (by simp [Bound.special,rule])
  simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨_,_,_,_,_,_,size⟩,_⟩,_⟩ := valid
  exact size

theorem snoc (b : RowBook src xs) (row : RowSpec src xs x) : RowBook src (xs ++ [x]) := by
  constructor
  · rw [List.map_append,List.map_singleton,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨b.parsed,row.parsed⟩
  · rw [List.map_append,List.map_singleton,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨b.clean,row.clean⟩
  · apply (List.reverse_perm _).nodup_iff.mp
    rw [←List.map_reverse,←previous,previous_snoc,List.map_cons,List.nodup_cons]
    refine ⟨row.fresh,?_⟩
    rw [previous,List.map_reverse]
    exact (List.reverse_perm _).nodup_iff.mpr b.unique
  · rw [List.map_append,List.map_singleton]
    exact scope_snoc b.scope (by simpa [previous] using row.resolved)
  · apply room_append _ b.room
    rw [headroom]
    cases hit : x.special with
    | none => rfl
    | some j =>
      refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,rfl⟩
      have check := row.room j hit
      rw [sent,preamble,List.length_append,List.length_cons,List.length_append,
        List.length_singleton] at check
      exact check
  · rw [List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨b.cap,payload_cap row⟩

end RowBook
end FormLang.Stage2.ModuleGuest
