import FormLang.Stage2.ModuleGuestLayout

/-! Source accounting for the large module format. Each declaration pays
for a keyword, a separator, a nonempty reporting name and a colon. The
joined term stream may also contain an LF between imports and locals,
which is not included in the sum of the two input lengths. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource

variable {imp root : Cells} {src : Source} {xs : List Bound} {ds : List Decl}

namespace Wire

/-- The shortest declaration is `def a:`. In particular the separator is
not optional: it is the character which stopped the keyword scanner. -/
theorem line_min {d : Decl} (parsed : read d.line = some d) : 6 ≤ d.line.length := by
  obtain ⟨key,_,ne,body,hd,_⟩ := read_exact parsed
  have keyword : 3 ≤ (token d.line).length := by
    simp only [declaration,Bool.or_eq_true,beq_iff_eq] at key
    rcases key with h | h <;> rw [h] <;> decide
  have name := List.length_pos_iff.mpr ne
  have line := congrArg List.length (line_split d)
  cases eq : d.line.dropWhile (!space ·) with
  | nil => rw [eq] at hd; contradiction
  | cons c cs =>
    have spaceAt := List.head_dropWhile_not (!space ·) (l := d.line) (by rw [eq]; simp)
    simp [eq] at spaceAt
    rw [eq] at line hd
    have rest : readName cs 58 = some (d.name,body) := by
      unfold readName at hd ⊢
      rw [show strip (c :: cs) = strip cs from List.dropWhile_cons_of_pos spaceAt] at hd
      exact hd
    obtain ⟨_,_,lead,gap,parts⟩ := name_span rest
    have suffix := congrArg List.length parts
    simp only [List.length_append,List.length_cons] at line suffix
    omega

private theorem joined_length (f : Decl → Cells) (ds : List Decl) :
    ([10].intercalate (ds.map f)).length =
      (ds.map fun d => (f d).length).sum + (ds.length - 1) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases ds with
    | nil => simp
    | cons e es =>
      rw [List.map_cons,List.intercalate_cons_of_ne_nil (by simp),List.length_append,ih]
      simp only [List.length_append,List.length_nil,List.map_cons,List.sum_cons,List.length_cons]
      omega

theorem lines_append_le (ds es : List Decl) :
    (lines (ds ++ es)).length ≤ (lines ds).length + (lines es).length + 1 := by
  simp only [lines,joined_length]
  rw [List.length_append,List.map_append,List.sum_append]
  omega

private theorem count_bytes (declared : ∀ d ∈ ds, read d.line = some d) :
    ds.length * 6 ≤ (lines ds).length := by
  rw [lines,joined_length]
  apply Nat.le_trans _ (Nat.le_add_right ..)
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp declared
    rw [List.length_cons,List.map_cons,List.sum_cons]
    have := line_min head
    have := ih tail
    omega

theorem lines_bound (parsed : Parsed true imp root src) :
    (lines src.decls).length ≤ imp.length + root.length + 1 := by
  have left : lines src.imported = imp := congrArg Prod.fst parsed.exact
  obtain ⟨pre,right⟩ := locals_suffix parsed
  apply Nat.le_trans (lines_append_le src.imported src.locals)
  rw [left,right,List.length_append]; omega

/-- The declaration counter fits even without a strict input bound. -/
theorem declaration_count (parsed : Parsed true imp root src) : src.decls.length ≤ 131072 := by
  have bytes := count_bytes parsed.declared
  have len := lines_bound parsed
  have span := parsed.span
  simp only [spanOK,budget,ite_true,Bool.and_eq_true,decide_eq_true_eq] at span
  omega

theorem terms_sublist (xs : List Bound) : (terms xs).Sublist (xs.map Bound.decl) := by
  unfold terms
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [List.map_cons,List.filterMap_cons]
    cases rule : x.decl.rule with
    | term => simp only [Bound.term,rule]; exact .cons_cons _ ih
    | affine | logic => simp only [Bound.term,rule]; exact .cons _ ih

private theorem names_le (declared : ∀ d ∈ ds, read d.line = some d) :
    (namesText ds).length ≤ (lines ds).length := by
  rw [namesText,lines,joined_length,joined_length]
  apply Nat.add_le_add_right
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp declared
    exact Nat.add_le_add (Nat.le_of_lt (name_shorter head)) (ih tail)

private theorem lines_mono {es : List Decl} (sub : ds.Sublist es) :
    (lines ds).length ≤ (lines es).length := by
  rw [lines,lines,joined_length,joined_length]
  refine Nat.add_le_add ?_ (Nat.sub_le_sub_right sub.length_le _)
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons d _ ih => exact Nat.le_trans ih (Nat.le_add_left ..)
  | cons_cons d _ ih => exact Nat.add_le_add_left ih _

end Wire

/-- This applies to a prefix too, before its remaining declarations have
been scanned or resolved. -/
theorem terms_le (declared : ∀ d ∈ xs.map Bound.decl, read d.line = some d) :
    (namesText (terms xs)).length ≤ (lines (terms xs)).length ∧
      (lines (terms xs)).length ≤ (lines (xs.map Bound.decl)).length := by
  have sub := Wire.terms_sublist xs
  exact ⟨Wire.names_le (fun d mem => declared d (sub.subset mem)),Wire.lines_mono sub⟩

/-- The strict bound pays for a possible extra LF joining the sections. -/
theorem term_bounds (parsed : Parsed true imp root src) (scope : Scoped [] src.decls xs)
    (sum : imp.length + root.length < 786432) :
    (namesText (terms xs)).length ≤ 786432 ∧ (lines (terms xs)).length ≤ 786432 := by
  obtain ⟨names,text⟩ := terms_le (xs := xs) (by rw [scope.cover]; exact parsed.declared)
  rw [scope.cover] at text
  have := Wire.lines_bound parsed
  omega

end FormLang.Stage2.ModuleGuest
