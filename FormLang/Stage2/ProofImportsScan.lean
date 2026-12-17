import FormLang.Stage2.ProofSource

/-! The `sys` and line loops of `bootstrap/imports.form`, over unframed file
bytes. This is earlier than `module.form`: e.g. a comment can contain bytes
that would not be admitted in the normalized sections. -/
namespace FormLang.Stage2.ProofImports
open ProofJobs

abbrev Bytes (xs : Cells) := ∀ c ∈ xs, 1 ≤ c ∧ c ≤ 255

/-- The first character excludes digits. This check applies to sibling stems
and to the entire stripped argument of `import`, not to the root stem. -/
def identifier : Cells → Bool
  | [] => false
  | c :: cs => decide (c = 95 ∨ 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122) &&
    cs.all ProofSource.identChar

def white (c : Nat) := decide (c = 32 ∨ 9 ≤ c ∧ c ≤ 13)

def rawSys (src : Cells) : Bool :=
  src.any ProofSource.opcode && src.all (fun c => white c || ProofSource.opcode c)

/-- CR and LF are independent breaks. An empty line never closes a proof. -/
def lines (src : Cells) := (src.map (fun c => if c = 13 then 10 else c)).splitOn 10

def text (row : Cells) :=
  (((row.takeWhile (· != 35)).dropWhile white).reverse.dropWhile white).reverse

/-- A bad import is reported only *after* processing the valid prefix of
references. For example a cycle in that prefix wins over a later bad line. -/
structure Parsed where
  refs : List Cells
  body : Cells
  bad : Bool
  deriving DecidableEq

private structure Cursor where
  refs : List Cells := []
  out : Cells := []
  proofOpen : Bool := false
  bad : Bool := false

-- Store both lists backwards. Nonempty `out` is the guest's pending ≠ 0.
private def step (s : Cursor) (row : Cells) : Cursor :=
  let t := text row
  if s.bad || t.isEmpty then s else
  let key := t.takeWhile (!white ·)
  if key = ProofSource.ascii "import" then
    let name := (t.dropWhile (!white ·)).dropWhile white
    if s.out.isEmpty && identifier name then { s with refs := name :: s.refs }
    else { s with bad := true }
  else
    let decl := key == ProofSource.ascii "def" || key == ProofSource.ascii "theorem"
    let join := s.proofOpen && !decl && (row.head? == some 32 || row.head? == some 9)
    let prev := if s.out.isEmpty then [] else (if join then 32 else 10) :: s.out
    { s with out := t.reverse ++ prev, proofOpen := decl || join }

def parse (src : Cells) : Parsed :=
  let s := (lines src).foldl step {}
  ⟨s.refs.reverse, s.out.reverse, s.bad⟩

private theorem text_sublist (row : Cells) : List.Sublist (text row) row := by
  unfold text
  have h := (List.dropWhile_sublist (l := ((row.takeWhile (· != 35)).dropWhile white).reverse)
    white).reverse
  rw [List.reverse_reverse] at h
  exact h.trans ((List.dropWhile_sublist _).trans (List.takeWhile_sublist _))

-- One extra slot for the leading separator of a nonempty local section.
-- Each import costs at least one content byte and its line slot.
private def weight (s : Cursor) :=
  s.out.length + 2 * s.refs.length + (if s.out.isEmpty then 0 else 1)

private theorem step_weight (s : Cursor) (row : Cells) :
    weight (step s row) ≤ weight s + row.length + 1 := by
  have len := (text_sublist row).length_le
  unfold step
  dsimp only
  split
  · omega
  rename_i ne
  have pos : 0 < (text row).length := List.length_pos_iff.mpr (by
    intro eq
    simp [eq] at ne)
  split
  · split
    · simp only [weight, List.length_cons]; omega
    · simp only [weight]; omega
  · have slot (l : Cells) : (if l.isEmpty then 0 else 1) ≤ 1 := by split <;> decide
    unfold weight
    split <;> simp only [List.length_append, List.length_reverse, List.length_nil,
      List.length_cons] <;> apply Nat.le_trans (Nat.add_le_add_left (slot _) _) <;> omega

private theorem weight_lines (s : Cursor) (rs : List Cells) :
    weight (rs.foldl step s) ≤ weight s + ([10].intercalate rs).length + 1 := by
  induction rs generalizing s with
  | nil => simp
  | cons row rs ih =>
    have head := step_weight s row
    cases rs with
    | nil => simpa using head
    | cons r rs =>
      have tail := ih (step s row)
      rw [List.foldl_cons, List.intercalate_cons_cons]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- Reserve one byte for *each* reference. This pays even for the LF
between two nonempty files with neither a final nor an initial line break. -/
theorem parse_bounds (src : Cells) :
    (parse src).body.length + (parse src).refs.length ≤ src.length := by
  have h := weight_lines {} (lines src)
  unfold lines at h
  rw [List.intercalate_splitOn, List.length_map] at h
  change weight ((lines src).foldl step {}) ≤ 0 + src.length + 1 at h
  simp only [parse,List.length_reverse]
  unfold weight at h
  split at h
  · rename_i empty
    rw [List.isEmpty_iff.mp empty,List.length_nil] at h ⊢
    omega
  · omega

private def Clean (s : Cursor) : Prop := Bytes s.out ∧ ∀ n ∈ s.refs, identifier n = true

private theorem step_clean {s : Cursor} {row : Cells} (ok : Clean s) (bytes : Bytes row) :
    Clean (step s row) := by
  unfold step
  dsimp only
  split
  · exact ok
  split
  · split
    · rename_i valid
      exact ⟨ok.1,List.forall_mem_cons.mpr ⟨(Bool.and_eq_true_iff.mp valid).2,ok.2⟩⟩
    · exact ok
  · refine ⟨List.forall_mem_append.mpr ⟨?_,?_⟩,ok.2⟩
    · intro c hc
      exact bytes c ((text_sublist row).subset (List.mem_reverse.mp hc))
    · split
      · simp
      · exact List.forall_mem_cons.mpr ⟨by split <;> decide,ok.1⟩

private theorem clean_lines {s : Cursor} {rs : List Cells} (ok : Clean s)
    (bytes : Bytes ([10].intercalate rs)) : Clean (rs.foldl step s) := by
  induction rs generalizing s with
  | nil => exact ok
  | cons row rs ih =>
    cases rs with
    | nil => rw [List.intercalate_singleton] at bytes; exact step_clean ok bytes
    | cons r rs =>
      rw [List.intercalate_cons_cons] at bytes
      obtain ⟨head,tail⟩ := List.forall_mem_append.mp bytes
      exact ih (step_clean ok (List.forall_mem_append.mp head).1) tail

theorem parse_clean {src : Cells} (bytes : Bytes src) :
    Bytes (parse src).body ∧ ∀ n ∈ (parse src).refs, identifier n = true := by
  have h : Bytes ([10].intercalate (lines src)) := by
    rw [lines,List.intercalate_splitOn]
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    split
    · decide
    · exact bytes _ hb
  have clean := clean_lines (s := {}) (by simp [Clean, Bytes]) h
  simpa only [Clean,parse,Bytes,List.mem_reverse] using clean

private theorem lf_split (src : Cells) :
    ∀ row ∈ src.splitOn 10, 10 ∉ row ∧ row.Sublist src := by
  induction src with
  | nil => simp
  | cons x xs ih =>
    have old : ∀ r ∈ xs.splitOn 10, 10 ∉ r ∧ r.Sublist (x :: xs) := fun r mem =>
      ⟨(ih r mem).1,.cons x (ih r mem).2⟩
    rw [List.splitOn_cons_eq_ite_modifyHead]
    split
    · exact List.forall_mem_cons.mpr ⟨by simp,old⟩
    · rename_i diff
      obtain ⟨r,rs,eq⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil 10 xs)
      rw [eq] at ih old ⊢
      obtain ⟨clean,sub⟩ := ih r (.head _)
      have ne : 10 ≠ x := fun h => diff (beq_iff_eq.mpr h.symm)
      exact List.forall_mem_cons.mpr ⟨⟨by simp [ne,clean],.cons_cons x sub⟩,
        (List.forall_mem_cons.mp old).2⟩

private theorem row_split {src row : Cells} (mem : row ∈ ProofSource.rows src) :
    src ≠ [] ∧ row ∈ src.splitOn 10 := by
  unfold ProofSource.rows at mem
  split at mem
  · contradiction
  · rename_i ne
    exact ⟨fun eq => ne (List.isEmpty_iff.mpr eq),mem⟩

theorem row_sublist {src row : Cells} (mem : row ∈ ProofSource.rows src) : row.Sublist src :=
  (lf_split src row (row_split mem).2).2

-- Quantify over an LF-free continuation so a joined proof line can extend
-- the last row without reconstructing the earlier output of the fold.
private def Filled (s : Cursor) : Prop :=
  s.out ≠ [] → ∀ tail : Cells, 10 ∉ tail → ∀ r ∈ (s.out.reverse ++ tail).splitOn 10, r ≠ []

private theorem step_filled {s : Cursor} {row : Cells} (ok : Filled s) (no : 10 ∉ row) :
    Filled (step s row) := by
  unfold step
  dsimp only
  split
  · exact ok
  rename_i active
  split
  · split <;> exact ok
  · have ne : text row ≠ [] := by intro eq; simp [eq] at active
    have noText : 10 ∉ text row := fun h => no ((text_sublist row).subset h)
    intro _ tail clean
    have none : 10 ∉ text row ++ tail := by simp [noText,clean]
    have last : ∀ l ∈ (text row ++ tail).splitOn 10, l ≠ [] := by
      rw [List.splitOn_eq_singleton none]
      simp [ne]
    simp only [List.reverse_append,List.reverse_reverse,List.append_assoc]
    split
    · simpa using last
    · rename_i notEmpty
      have prev : s.out ≠ [] := fun h => notEmpty (List.isEmpty_iff.mpr h)
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      split
      · exact ok prev _ (by simp [none])
      · rw [List.splitOn_append_cons_self]
        exact List.forall_mem_append.mpr ⟨by simpa using ok prev [] (by simp),last⟩

private theorem filled_lines {s : Cursor} {rs : List Cells} (ok : Filled s)
    (clean : ∀ r ∈ rs, 10 ∉ r) : Filled (rs.foldl step s) := by
  induction rs generalizing s with
  | nil => exact ok
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp clean
    exact ih (step_filled ok head) tail

/-- Normalization can emit an empty body, but not an empty row. This holds
even for the body prefix retained on a bad import. -/
theorem parse_rows (src : Cells) : ∀ r ∈ ProofSource.rows (parse src).body, r ≠ [] := by
  have ok := filled_lines (s := {}) (rs := lines src) (by simp [Filled])
    (fun r mem => (lf_split _ r mem).1)
  intro r mem
  obtain ⟨ne,member⟩ := row_split mem
  have prev : ((lines src).foldl step {}).out ≠ [] := fun eq => ne (by simp [parse,eq])
  exact ok prev [] (by simp) r (by simpa only [List.append_nil,parse] using member)

end FormLang.Stage2.ProofImports
