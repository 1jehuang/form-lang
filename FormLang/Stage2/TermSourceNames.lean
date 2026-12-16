import FormLang.Stage2.TermSource
import FormLang.Stage2.ProofSourceLex

/-!
The reporting names produced by `module.form` and the declaration names
bound by `parse.form` come from different scanners. Relate them on the
actual same line, without taking name agreement as an extra check or a
hypothesis. The module scanner admits numeric initials and broader spaces,
but both scans must succeed here.
-/
namespace FormLang.Stage2.TermSource

private theorem producerSpace {c : Nat} (h : space c = true) : ProofSource.space c = true := by
  simp [space, ProofSource.space] at *
  omega

private theorem producerLetter {c : Nat} (h : letter c = true) : ProofSource.space c = false := by
  simp [letter, initial, digit, ProofSource.space] at *
  omega

private theorem producerIdent : ProofSource.identChar = letter := by
  funext c
  apply Bool.eq_iff_iff.mpr
  simp [ProofSource.identChar, letter, initial, digit]
  omega

private theorem initial_letter {c : Nat} (h : initial c = true) : letter c = true := by
  simp [letter,h]

private theorem afterKeyword {c cs k rest n g ts}
    (piece : Piece c cs (.decl k) rest) (tail : Tokens false rest (⟨.ident n,g⟩ :: ts)) :
    (c :: cs).dropWhile (!ProofSource.space ·) = rest := by
  cases piece with
  | mark _ _ mark =>
    unfold punctuation at mark
    repeat' first | split at mark | cases mark
  | @word _ w _ _ start run _ =>
    have chars : ∀ a ∈ w, (!ProofSource.space a) = true := fun a mem => by
      simp [producerLetter (run.all a mem)]
    rw [List.dropWhile_cons_of_pos (by simp [producerLetter (initial_letter start)]),
      List.dropWhile_append_of_pos chars]
    have bound := run.boundary
    cases tail with
    | skip space _ => simp [producerSpace space]
    | @emit _ next _ _ _ _ _ ident _ =>
      obtain ⟨_,_,_,first,_⟩ := ident.ident
      change letter next = false at bound
      rw [initial_letter first] at bound
      contradiction

private theorem headerName {bytes gap n g ts} (h : Tokens gap bytes (⟨.ident n,g⟩ :: ts)) :
    (ProofSource.strip bytes).takeWhile ProofSource.identChar = n := by
  induction bytes generalizing gap with
  | nil => cases h
  | cons c cs ih =>
    cases h with
    | skip space tail => simpa [ProofSource.strip, producerSpace space] using ih tail
    | @emit _ _ _ _ rest _ _ ident _ =>
      obtain ⟨w, rfl, rfl, first, run, _⟩ := ident.ident
      have start := initial_letter first
      simp only [ProofSource.strip, producerLetter start, List.dropWhile_cons_of_neg,
        Bool.false_eq_true, not_false_eq_true, producerIdent, List.takeWhile_cons_of_pos start,
        List.takeWhile_append_of_pos run.all]
      have bound := run.boundary
      cases rest with
      | nil => simp
      | cons x xs =>
        change letter x = false at bound
        simp [bound]

/-- Both scanners select the same occurrence: after the declaration
keyword, before the colon, including every continuation character. -/
theorem Line.reported {line row d} (p : Line line row) (read : ProofSource.read line = some d) :
    row.name = d.name := by
  obtain ⟨decl,_,_,_,header,_⟩ := ProofSource.read_exact read
  have name := (ProofSource.name_span header).2.1
  cases p with
  | mk tokens _ _ _ _ _ =>
    cases tokens with
    | skip sp _ =>
      simp [ProofSource.declaration, ProofSource.token, producerSpace sp] at decl
      contradiction
    | emit _ piece tail =>
      rw [afterKeyword piece tail, headerName tail] at name
      exact name.symm

private theorem Batch.reported {expand g lines rows ws} (p : Batch expand g lines rows ws)
    {ds : List ProofSource.Decl} (same : lines = ds.map ProofSource.Decl.line)
    (read : ∀ d ∈ ds, ProofSource.read d.line = some d) :
    rows.map Row.name = ds.map ProofSource.Decl.name := by
  induction p generalizing ds with
  | nil => cases ds <;> simp_all
  | cons parsed _ _ _ ih =>
    cases ds with
    | nil => contradiction
    | cons d rest =>
      obtain ⟨rfl,eq⟩ := List.cons.inj same
      obtain ⟨found,later⟩ := List.forall_mem_cons.mp read
      rw [List.map_cons, List.map_cons, parsed.reported found, ih eq later]

theorem Parsed.reported {m expand f} {ds : List ProofSource.Decl}
    (p : Parsed m expand ([10].intercalate (ds.map ProofSource.Decl.line)) f)
    (nonempty : ds ≠ []) (clean : ∀ d ∈ ds, 10 ∉ d.line)
    (read : ∀ d ∈ ds, ProofSource.read d.line = some d) :
    f.names = ds.map ProofSource.Decl.name := by
  apply p.batch.reported _ read
  exact List.splitOn_intercalate 10 (by simpa) (by simpa)

end FormLang.Stage2.TermSource
