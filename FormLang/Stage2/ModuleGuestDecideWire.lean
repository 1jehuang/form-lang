import FormLang.Stage2.ModuleGuestDecideWireBounds
import FormLang.Stage2.ModuleGuestDecideWireJob
import FormLang.Stage2.ProofImportsScan

/-! Derive large-frame wire validity before constructing a `Planned` witness.
The input bound reserves space for one possible inter-section LF. The
expanded logic payload and total output limits remain explicit guards.
This is a framing result, not a proof verdict or a guest execution. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource

variable {imp root : Cells} {src : Source} {xs : List Bound} {prior ds : List Decl}

namespace Wire

private theorem dependency_chars {names gs : List Cells}
    (declared : ∀ d ∈ prior, read d.line = some d)
    (clean : ∀ d ∈ prior, ∀ c ∈ d.line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127)
    (deps : Dependencies prior names gs) :
    ∀ g ∈ gs, ∀ c ∈ g, 1 ≤ c ∧ c ≤ 127 := by
  induction deps with
  | nil => simp
  | cons prev _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih⟩
    obtain ⟨line,l,mem,rfl⟩ := prev
    intro c h
    have sub := logic_subset (l := l) (declared _ mem) rfl
    have := clean _ mem c (sub (List.mem_append_left _ h))
    omega

/-- Resolution can only copy goals of previously scanned logic declarations. -/
theorem resolved_chars {r : Rule} {gs : List Cells}
    (declared : ∀ d ∈ prior, read d.line = some d)
    (clean : ∀ d ∈ prior, ∀ c ∈ d.line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127)
    (resolved : Resolved prior r gs) :
    ∀ g ∈ gs, ∀ c ∈ g, 1 ≤ c ∧ c ≤ 127 := by
  cases r with
  | term | affine => rw [Resolved] at resolved; simp [resolved]
  | logic l => exact dependency_chars declared clean resolved.1

private theorem scoped_chars (parsed : Parsed true imp root src) (scope : Scoped prior ds xs)
    (cover : prior.reverse ++ ds = src.decls) :
    ∀ x ∈ xs, ∀ g ∈ x.premises, ∀ c ∈ g, 1 ≤ c ∧ c ≤ 127 := by
  induction scope with
  | nil => simp
  | @cons prior d ds gs rest hd _ ih =>
    have known : prior ⊆ src.decls := by
      rw [←cover]
      exact fun _ h => List.mem_append_left _ (List.mem_reverse.mpr h)
    exact List.forall_mem_cons.mpr ⟨resolved_chars (fun d h => parsed.declared d (known h))
      (fun _ h => declared_clean parsed (known h)) hd,ih (by simpa using cover)⟩

/-- Imports are term declarations only. Both other job kinds must use a
root line, so the smaller root limit suffices for the local size guard. -/
private theorem special_size {x : Bound} {j : Job} (parsed : Parsed true imp root src)
    (mem : x.decl ∈ src.decls) (hit : x.special = some j) : x.decl.line.length ≤ 131072 := by
  rcases List.mem_append.mp mem with imported | localRow
  · simp [Bound.special,(parsed.imports _ imported).1] at hit
  · have row : x.decl.line ∈ rows root := by
      rw [parsed.partition]
      exact List.mem_append_right _ (List.mem_map_of_mem localRow)
    have span := parsed.span
    simp only [spanOK,Bool.and_eq_true,decide_eq_true_eq] at span
    exact Nat.le_trans (ProofImports.row_sublist row).length_le span.1.1.2

private theorem joined_chars {rs : List Cells}
    (clean : ∀ r ∈ rs, ∀ c ∈ r, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127) :
    ∀ c ∈ [10].intercalate rs, 1 ≤ c ∧ c ≤ 127 := by
  induction rs with
  | nil => simp
  | cons row rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp clean
    have chars : ∀ c ∈ row, 1 ≤ c ∧ c ≤ 127 := by
      intro c h
      have := head c h
      omega
    by_cases empty : rs = []
    · simpa [empty] using chars
    rw [List.intercalate_cons_of_ne_nil empty]
    exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨chars,by decide⟩,ih tail⟩

private theorem program_valid (parsed : Parsed true imp root src) :
    src.program.length ≤ 131072 ∧ src.program.all (fun c => decide (1 ≤ c ∧ c ≤ 255)) = true := by
  have span := parsed.span
  simp only [spanOK,Bool.and_eq_true,decide_eq_true_eq] at span
  have len := join_prefix src.body (src.locals.map Decl.line)
  have eq : [10].intercalate (src.body ++ src.locals.map Decl.line) = root :=
    congrArg Prod.snd parsed.exact
  rw [eq] at len
  refine ⟨Nat.le_trans len span.1.1.2,List.all_eq_true.mpr ?_⟩
  have chars := joined_chars (rs := src.body) fun r h => rows_clean span.2 r
    (by rw [parsed.partition]; exact List.mem_append_left _ h)
  intro c h
  have := chars c h
  exact decide_eq_true (by omega)

private theorem group_valid (declared : ∀ d ∈ ds, read d.line = some d)
    (clean : ∀ d ∈ ds, ∀ c ∈ d.line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127)
    (headings : (namesText ds).length ≤ 786432) (text : (lines ds).length ≤ 786432) :
    (group ds).all (Job.valid true) = true := by
  by_cases empty : ds = []
  · simp [empty,group]
  have nonempty : 0 < (lines ds).length := by
    obtain ⟨d,ds,rfl⟩ := List.exists_cons_of_ne_nil empty
    have := line_min (declared d (.head _))
    have bound := join_prefix [d.line] (ds.map Decl.line)
    rw [List.intercalate_singleton] at bound
    exact Nat.lt_of_lt_of_le (by omega) bound
  have chars : ∀ c ∈ lines ds, 1 ≤ c ∧ c ≤ 127 := by
    apply joined_chars
    intro r h
    obtain ⟨d,mem,rfl⟩ := List.mem_map.mp h
    exact clean d mem
  simp only [group,List.isEmpty_iff,ite_eq_right empty,List.all_cons,List.all_nil,Bool.and_true,
    Job.valid,Job.heading,List.length_cons,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨by decide,by decide,by simp [empty],Or.inl trivial,Nat.succ_le_succ headings,nonempty,text⟩,
    List.all_eq_true.mpr ?_⟩,List.all_eq_true.mpr (fun c h => decide_eq_true (chars c h))⟩
  intro n h
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp h
  exact report_name (declared d mem)

private theorem special_first (xs : List Bound) (ds : List Decl) :
    ordered (xs.filterMap Bound.special ++ group ds) = true := by
  induction xs with
  | nil => cases ds <;> simp [group,ordered]
  | cons x xs ih => cases r : x.decl.rule <;> simp [Bound.special,r,ordered,ih]

private theorem jobs_valid (parsed : Parsed true imp root src) (scope : Scoped [] src.decls xs)
    (sum : imp.length + root.length < 786432)
    (cap : ∀ x ∈ xs, ∀ l, x.decl.rule = .logic l → (l.payload x.premises).length ≤ 262144) :
    (jobs xs).all (Job.valid true) = true := by
  rw [jobs,List.all_append,Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro j h
    obtain ⟨x,mem,hit⟩ := List.mem_filterMap.mp h
    have decl : x.decl ∈ src.decls := by rw [←scope.cover]; exact List.mem_map_of_mem mem
    exact special_valid (parsed.declared _ decl) (declared_clean parsed decl)
      (special_size parsed decl hit) (scoped_chars parsed scope rfl x mem) (cap x mem) j hit
  · have sub : (terms xs).Sublist src.decls := by rw [←scope.cover]; exact terms_sublist xs
    obtain ⟨headings,text⟩ := term_bounds parsed scope sum
    exact group_valid (fun d h => parsed.declared d (sub.subset h))
      (fun _ h => declared_clean parsed (sub.subset h)) headings text

end Wire

/-- The wire reader accepts the generated module from syntax, scope and
numeric guards alone. No output validity or guest run is assumed. -/
theorem wire_valid {p : Plan} (parsed : Parsed true imp root p.source)
    (scope : Scoped [] p.source.decls p.assigned) (sum : imp.length + root.length < 786432)
    (size : p.emit.bytes.length ≤ 1048576)
    (cap : ∀ x ∈ p.assigned, ∀ l, x.decl.rule = .logic l → (l.payload x.premises).length ≤ 262144) :
    p.emit.valid true p.n = true := by
  have countEq := (jobs_perm p.assigned).length_eq
  rw [scope.cover,List.length_map] at countEq
  have lang : p.source.language = 1 ∨ p.source.language = 2 := by
    unfold Source.language; split <;> simp
  obtain ⟨len,program⟩ := Wire.program_valid parsed
  simp only [Module.valid,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨lang,len,size,Wire.declaration_count parsed,countEq⟩,program⟩,
    Wire.jobs_valid parsed scope sum cap⟩,Wire.special_first _ _⟩

end FormLang.Stage2.ModuleGuest
