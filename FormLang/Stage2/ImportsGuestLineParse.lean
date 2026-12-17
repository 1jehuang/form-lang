import FormLang.Stage2.ImportsGuestLineParts

/-!
# One-row equations for `ProofImports.parse`

The guest stores output in forward order and resets pending at resume.
Expose the fold one row at a time, tracking the open-proof bit and removing
only the already processed references. An invalid later import cannot mask
an earlier reference.
-/
namespace FormLang.Stage2.ImportsGuest.Line
open ProofJobs ProofImports
open ProofSource (ascii)

structure History where
  body : Cells := []
  proofOpen : Bool := false

def declares (k : Cells) : Bool := k == ascii "def" || k == ascii "theorem"

def indented (row : Cells) : Bool := row.head? == some 32 || row.head? == some 9

def joins (h : History) (row : Cells) : Bool :=
  h.proofOpen && !declares (key (text row)) && indented row

def History.more (h : History) (row : Cells) : History :=
  let sep := if h.body = [] then [] else [if joins h row then 32 else 10]
  ⟨h.body ++ (sep ++ text row), declares (key (text row)) || joins h row⟩

theorem History.grows (h : History) (row : Cells) : h.body.length ≤ (h.more row).body.length := by
  simp only [more, List.length_append]; omega

theorem History.nonempty (h : History) {row} (ne : text row ≠ []) : (h.more row).body ≠ [] := by
  simp [more, ne]

def prepend (name : Cells) (p : Parsed) : Parsed := ⟨name :: p.refs, p.body, p.bad⟩

-- Refer to the parser's actual private fold, without changing its public API.
open Lean in
local macro "scan%" n:ident : term =>
  pure (mkIdent (Name.num `_private.FormLang.Stage2.ProofImportsScan 0 ++
    (`FormLang.Stage2.ProofImports ++ n.getId)))

open Lean in
local macro "unfold_scan_step" : tactic => do
  let i := mkIdent (Name.num `_private.FormLang.Stage2.ProofImportsScan 0 ++
    `FormLang.Stage2.ProofImports.step)
  `(tactic| unfold $i:ident)

private def cursor (refs : List Cells) (h : History) (bad : Bool) : scan% Cursor :=
  (scan% Cursor.mk) refs h.body.reverse h.proofOpen bad

private def finish (s : scan% Cursor) : Parsed :=
  ⟨((scan% Cursor.refs) s).reverse, ((scan% Cursor.out) s).reverse, (scan% Cursor.bad) s⟩

private def fold (rs : List Cells) (refs : List Cells) (h : History) : Parsed :=
  finish (rs.foldl (scan% step) (cursor refs h false))

private theorem step_eq (refs : List Cells) (h : History) (row : Cells) :
    (scan% step) (cursor refs h false) row =
      if text row = [] then cursor refs h false
      else if key (text row) = ascii "import" then
        if h.body = [] ∧ identifier (arg (text row)) then
          cursor (arg (text row) :: refs) h false
        else cursor refs h true
      else cursor refs (h.more row) false := by
  unfold_scan_step
  simp only [cursor, Bool.false_or, List.isEmpty_iff, List.reverse_eq_nil_iff,
    Bool.and_eq_true, key, arg, History.more, List.reverse_append,
    declares, joins, indented]
  by_cases e : h.body = [] <;> simp [e]

private theorem finish_cursor (refs : List Cells) (h : History) (bad : Bool) :
    finish (cursor refs h bad) = ⟨refs.reverse, h.body, bad⟩ := by
  simp [finish, cursor]

private theorem bad_fold (rs refs : List Cells) (h : History) :
    finish (rs.foldl (scan% step) (cursor refs h true)) = ⟨refs.reverse, h.body, true⟩ := by
  induction rs with
  | nil => exact finish_cursor ..
  | cons _ _ ih => exact ih

private theorem fold_cons (row : Cells) (rs refs : List Cells) (h : History) :
    fold (row :: rs) refs h =
    if text row = [] then fold rs refs h
    else if key (text row) = ascii "import" then
      if h.body = [] ∧ identifier (arg (text row)) then
        fold rs (arg (text row) :: refs) h
      else ⟨refs.reverse, h.body, true⟩
    else fold rs refs (h.more row) := by
  unfold fold
  rw [List.foldl_cons, step_eq]
  split
  · rfl
  split
  · split
    · rfl
    · exact bad_fold ..
  · rfl

private theorem fold_prepend (rs refs : List Cells) (h : History) (name : Cells) :
    fold rs (refs ++ [name]) h = prepend name (fold rs refs h) := by
  induction rs generalizing refs h with
  | nil =>
    change finish (cursor _ _ _) = prepend _ (finish (cursor _ _ _))
    simp [finish_cursor, prepend]
  | cons row rs ih =>
    rw [fold_cons, fold_cons]
    split
    · exact ih ..
    split
    · split
      · exact ih (_ :: refs) h
      · simp [prepend]
    · exact ih ..

/-- Continue the original fold, starting from a local body in forward order. -/
def remaining (h : History) (src : Cells) := fold (lines src) [] h

theorem parse_eq (src : Cells) : parse src = remaining {} src := rfl

theorem remaining_nil (h : History) : remaining h [] = ⟨[], h.body, false⟩ :=
  finish_cursor [] h false

variable {src row rest : Cells}

theorem Row.remaining_eq (r : Row src row rest) (h : History) :
    remaining h src =
    if text row = [] then remaining h rest
    else if key (text row) = ascii "import" then
      if h.body = [] ∧ identifier (arg (text row)) then
        prepend (arg (text row)) (remaining h rest)
      else ⟨[], h.body, true⟩
    else remaining (h.more row) rest := by
  have e : remaining h src = fold (row :: lines rest) [] h := by
    rcases r.lines_eq with ⟨rs, rfl⟩ | rs
    · rw [remaining, rs]
      have emp (s : scan% Cursor) : (scan% step) s [] = s := by
        unfold_scan_step
        simp [text]
      change finish ((scan% step) _ _) = finish ((scan% step) _ [])
      rw [emp]
    · rw [remaining, rs]
  have add := fold_prepend (lines rest) [] h (arg (text row))
  rw [List.nil_append] at add
  rw [e, fold_cons, add]
  rfl

theorem remaining_bounds (h : History) (src : Cells) :
    h.body.length ≤ (remaining h src).body.length ∧
    (h.body ≠ [] → (remaining h src).refs = []) := by
  induction src using (measure List.length).wf.induction generalizing h with
  | _ src ih =>
    by_cases ne : src = []
    · simp [ne, remaining_nil]
    obtain ⟨row, rest, r⟩ := Row.get src
    have tail := ih rest (r.shorter ne)
    rw [r.remaining_eq]
    split
    · exact tail h
    rename_i nonempty
    split
    · split
      · rename_i ok
        exact ⟨(tail h).1, fun nz => (nz ok.1).elim⟩
      · exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · obtain ⟨len, refs⟩ := tail (h.more row)
      exact ⟨Nat.le_trans (h.grows row) len, fun _ => refs (h.nonempty nonempty)⟩

end FormLang.Stage2.ImportsGuest.Line
