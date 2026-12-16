import FormLang.Stage2.ProofPlan
import FormLang.Stage2.LogicSourceLex

/-! The scope and declaration proofs supply the cleanliness and identifier
injectivity needed by the term and ledger elaborators. -/
namespace FormLang.Stage2.ProofSource
open ProofJobs

private theorem split_clean (b : Cells) : ∀ l ∈ b.splitOn 10, 10 ∉ l := by
  induction b with
  | nil => simp
  | cons x xs ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    split
    · simpa using ih
    · rename_i hx
      have ne : 10 ≠ x := Ne.symm (by simpa using hx)
      generalize xs.splitOn 10 = ls at ih ⊢
      cases ls with
      | nil => simp
      | cons a as => simp_all

private theorem row_clean {l b} (h : l ∈ rows b) : 10 ∉ l := by
  unfold rows at h
  split at h
  · contradiction
  · exact split_clean b l h

variable {large : Bool} {imp root : Cells} {s : Source} {p : Plan}

theorem Parsed.clean (ok : Parsed large imp root s) : ∀ d ∈ s.decls, 10 ∉ d.line := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact row_clean (ok.dependencies.symm ▸ List.mem_map_of_mem (f := Decl.line) h : d.line ∈ rows imp)
  · apply row_clean (b := root)
    rw [ok.partition]
    exact List.mem_append_right _ (List.mem_map_of_mem h)

theorem Parsed.name_bytes (ok : Parsed large imp root s) {d} (hd : d ∈ s.decls) :
    ∀ c ∈ d.name, c < 256 := by
  obtain ⟨_,_,_,_,name,_⟩ := read_exact (ok.declared d hd)
  rw [(name_span name).2.1]
  intro c hc
  have good := List.all_eq_true.mp List.all_takeWhile c hc
  simp only [identChar,decide_eq_true_eq] at good
  omega

theorem Parsed.distinct (ok : Parsed large imp root s) :
    ((s.decls.map Decl.name).map LogicSource.ident).Nodup := by
  have fits : ∀ n ∈ s.decls.map Decl.name, ∀ c ∈ n, c < 256 := by
    intro n hn
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hn
    exact ok.name_bytes hd
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun a b ne e =>
    ne (LogicSource.ident_injective (fits _ a) (fits _ b) e)) ok.names

theorem Scoped.split {a b : List Bound} {x : Bound} {prior ds}
    (h : Scoped prior ds (a ++ x :: b)) :
    Resolved ((a.map Bound.decl).reverse ++ prior) x.decl.rule x.premises := by
  induction a generalizing prior ds with
  | nil => cases h with | cons hd _ => exact hd
  | cons _ _ ih =>
    cases h with
    | cons _ tl => simpa using ih tl

theorem Planned.term_lines (h : Planned large imp root p) :
    let ds := ProofSource.terms p.assigned
    (∀ d ∈ ds, 10 ∉ d.line) ∧ (∀ d ∈ ds, read d.line = some d) := by
  rw [h.terms]
  exact ⟨fun d hd => h.parsed.clean d (List.mem_filter.mp hd).1,
    fun d hd => h.parsed.declared d (List.mem_filter.mp hd).1⟩

/-- A use has a matching earlier job, not merely a matching spelling in
some module. Its conclusion, not its elaborated goal, supplies the premise. -/
theorem Planned.use_before {a b : List Bound} {x : Bound} {q : Logic}
    (h : Planned large imp root p) (cut : p.assigned = a ++ x :: b)
    (rule : x.decl.rule = .logic q) {n} (used : n ∈ q.uses) :
    ∃ y ∈ a, ∃ r : Logic, y.decl.name = n ∧ y.decl.rule = .logic r ∧
      r.goal ∈ x.premises ∧ Job.mk 4 [n] (r.payload y.premises) ∈ a.filterMap Bound.special := by
  have scope := h.scope
  rw [cut] at scope
  have resolved := scope.split
  rw [rule,Resolved,List.append_nil] at resolved
  obtain ⟨g,hg,line,r,mem,rfl⟩ := resolved.1.lookup used
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
  exact ⟨y,hy,r,by rw [eq],by rw [eq],hg,List.mem_filterMap.mpr ⟨y,hy,by simp [Bound.special,eq]⟩⟩

end FormLang.Stage2.ProofSource
