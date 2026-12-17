import FormLang.Stage2.ModuleGuestContract

/-! Facts about the actual LF-separated rows of the two normalized source
sections. In particular the aggregate bound pays for the complete set of
six-cell trie nodes, even with no sharing between different names. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

private theorem clean_aux {xs rev : Cells} (ok : xs.all allowed = true)
    (prev : ∀ c ∈ rev, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127) :
    ∀ row ∈ List.splitOnPPrepend (· == 10) xs rev, ∀ c ∈ row, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127 := by
  induction xs generalizing rev with
  | nil => simpa using prev
  | cons x xs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.splitOnPPrepend_cons_eq_ite]
    split
    · exact List.forall_mem_cons.mpr ⟨by simpa using prev,ih (rev := []) b (by simp)⟩
    · rename_i different
      have := of_decide_eq_true a
      exact ih b (List.forall_mem_cons.mpr ⟨⟨by omega,fun h => different (beq_iff_eq.mpr h),
        by omega⟩,prev⟩)

theorem rows_clean {xs : Cells} (ok : xs.all allowed = true) :
    ∀ row ∈ rows xs, ∀ c ∈ row, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127 := by
  unfold rows
  split
  · simp
  · rw [List.splitOn_eq_splitOnP]
    exact clean_aux (rev := []) ok (by simp)

theorem join_append {a b : List Cells} (ha : a ≠ []) (hb : b ≠ []) :
    [10].intercalate (a ++ b) = [10].intercalate a ++ 10 :: [10].intercalate b := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.cons_append,List.intercalate_cons_of_ne_nil (by simp [hb])]
    by_cases nil : xs = []
    · subst xs; simp
    rw [List.intercalate_cons_of_ne_nil nil,ih nil]
    simp only [List.append_assoc]

theorem join_prefix (a b : List Cells) :
    ([10].intercalate a).length ≤ ([10].intercalate (a ++ b)).length := by
  by_cases ha : a = []
  · simp [ha]
  by_cases hb : b = []
  · simp [hb]
  rw [join_append ha hb,List.length_append]; omega

theorem join_suffix (a b : List Cells) :
    ∃ pre, [10].intercalate (a ++ b) = pre ++ [10].intercalate b := by
  by_cases ha : a = []
  · exact ⟨[],by simp [ha]⟩
  by_cases hb : b = []
  · exact ⟨[10].intercalate a,by simp [hb]⟩
  exact ⟨[10].intercalate a ++ [10],by rw [join_append ha hb,List.append_assoc]; rfl⟩

variable {xs imp root : Cells} {src : Source} {ds prior : List Decl} {d : Decl}

/-- The locals are stored contiguously right up to the second NUL. -/
theorem locals_suffix (ok : Parsed true imp root src) : ∃ pre, root = pre ++ lines src.locals := by
  have eq : [10].intercalate (src.body ++ src.locals.map Decl.line) = root :=
    congrArg Prod.snd ok.exact
  rw [←eq]; exact join_suffix _ _

theorem local_data {m : Nat → Nat} (ok : Parsed true imp root src)
    (data : At m (rootBase imp) (root ++ [0])) :
    At m (rootBase imp + root.length - (lines src.locals).length) (lines src.locals ++ [0]) := by
  obtain ⟨pre,eq⟩ := locals_suffix ok
  rw [eq,List.append_assoc] at data
  rw [eq,List.length_append,←Nat.add_assoc,Nat.add_sub_cancel]
  exact (At_append.mp data).2

theorem line_split (d : Decl) :
    token d.line ++ d.line.dropWhile (!space ·) = d.line := List.takeWhile_append_dropWhile

theorem name_shorter (ok : read d.line = some d) : d.name.length < d.line.length := by
  obtain ⟨_,_,_,body,hd,_⟩ := read_exact ok
  obtain ⟨_,_,lead,gap,h⟩ := name_span hd
  have eq := congrArg List.length (line_split d)
  rw [h] at eq
  simp only [List.length_append,List.length_cons] at eq
  omega

theorem nameSize_le (ok : ∀ d ∈ ds, read d.line = some d) : nameSize ds ≤ (lines ds).length := by
  induction ds with
  | nil => exact Nat.le_refl 0
  | cons d ds ih =>
    obtain ⟨head,tl⟩ := List.forall_mem_cons.mp ok
    have shorter := name_shorter head
    have bound := ih tl
    cases ds with
    | nil => simpa [nameSize,lines] using Nat.le_of_lt shorter
    | cons e es =>
      change d.name.length + nameSize (e :: es) ≤ _
      have h : lines (d :: e :: es) = d.line ++ 10 :: lines (e :: es) := by
        simp [lines,List.intercalate_cons_cons]
      rw [h,List.length_append,List.length_cons]; omega

theorem nameSize_append (ds es : List Decl) :
    nameSize (ds ++ es) = nameSize ds + nameSize es := by simp [nameSize]

theorem nameSize_reverse (ds : List Decl) : nameSize ds.reverse = nameSize ds := by
  simp [nameSize]

theorem nameSize_bound (ok : Parsed true imp root src) : nameSize src.decls ≤ 786432 := by
  obtain ⟨a,b⟩ := List.forall_mem_append.mp ok.declared
  have left := nameSize_le a
  have right := nameSize_le b
  have eq : lines src.imported = imp := congrArg Prod.fst ok.exact
  rw [eq] at left
  obtain ⟨pre,suffixEq⟩ := locals_suffix ok
  have span := ok.span
  simp only [spanOK,budget,ite_true,Bool.and_eq_true,decide_eq_true_eq,suffixEq,List.length_append] at span
  rw [Source.decls,nameSize_append]; omega

theorem declared_clean (ok : Parsed true imp root src) (mem : d ∈ src.decls) :
    ∀ c ∈ d.line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127 := by
  have span := ok.span
  simp only [spanOK,Bool.and_eq_true] at span
  rcases List.mem_append.mp mem with m | m
  · exact rows_clean span.1.2 _ (by rw [ok.dependencies]; exact List.mem_map_of_mem m)
  · exact rows_clean span.2 _ (by rw [ok.partition]; exact List.mem_append_right _ (List.mem_map_of_mem m))

end FormLang.Stage2.ModuleGuest
