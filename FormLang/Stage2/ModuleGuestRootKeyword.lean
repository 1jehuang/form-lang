import FormLang.Stage2.ModuleGuestRootWord

/-! Two uses of the same keyword recognizer. At the beginning of a line
only whitespace ends a token. Inside a statement, `term` may also run up
against a left parenthesis. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {xs : Cells} {s t : St}

private theorem after_token (xs : Cells) : (xs.dropWhile (!space ·)).headD 32 ≤ 32 := by
  have h := List.head?_dropWhile_not (!space ·) xs
  cases eq : xs.dropWhile (!space ·) with
  | nil => exact Nat.le_refl _
  | cons c cs => rw [eq] at h; simpa [space] using h

/-- The ordinary token path also applies inside a rule, unless a `term(`
prefix truncates the token. -/
theorem tokenKeyword (ok : ∀ c ∈ xs, c ≤ 127) (data : At s.mem (s.regs R.p) xs)
    (stop : s.regs R.p + xs.length = s.regs R.stop)
    (guard : s.regs R.p ≠ s.regs R.line → ∀ tail, token xs ≠ ascii "term" ++ 40 :: tail) :
    ∃ t, Word.Result (token xs) s t := by
  have eq : token xs ++ xs.dropWhile (!space ·) = xs := List.takeWhile_append_dropWhile
  exact Word.run (rest := xs.dropWhile (!space ·)) (Word.token_valid ok) (by rwa [eq])
    (by rwa [eq]) guard (.inl (after_token xs))

structure RuleKey (xs : Cells) (s t : St) : Prop where
  run : Run B.keyword s B.rule t
  mem : t.mem = s.mem
  regs : ∀ i, i ≠ R.p → i ≠ R.ch → i ≠ R.start → i ≠ R.key → t.regs i = s.regs i
  start : t.regs R.start = s.regs R.p
  term : t.regs R.key = 244939117 ↔
    xs.take 4 = ascii "term" ∧ ((xs.drop 4).headD 32 ≤ 32 ∨ (xs.drop 4).headD 32 = 40)
  affine : t.regs R.key = 3360490682213 ↔ token xs = ascii "affine"
  logic : t.regs R.key = 29225514211 ↔ token xs = ascii "logic"
  term_p : t.regs R.key = 244939117 → t.regs R.p = s.regs R.p + 4
  affine_p : t.regs R.key = 3360490682213 → t.regs R.p = s.regs R.p + 6
  logic_p : t.regs R.key = 29225514211 → t.regs R.p = s.regs R.p + 5

private theorem rule {w : Cells} (out : Word.Result w s t) (diff : s.regs R.p ≠ s.regs R.line) :
    Run B.keyword s B.rule t := by
  have neq : t.regs R.start ≠ t.regs R.line := by
    rw [out.start,out.regs _ (by decide) (by decide) (by decide) (by decide)]; exact diff
  exact out.run.trans (.yes (decide_eq_true neq) .refl)

/-- Execution on the suffix after `rule_space` has finished skipping spaces.
A missed comparison still reaches the guest rule tests with its full frame. -/
theorem ruleKeyword (diff : s.regs R.p ≠ s.regs R.line) (ok : ∀ c ∈ xs, c ≤ 127)
    (data : At s.mem (s.regs R.p) xs) (stop : s.regs R.p + xs.length = s.regs R.stop) :
    ∃ t, RuleKey xs s t := by
  by_cases term : xs.take 4 = ascii "term" ∧ ((xs.drop 4).headD 32 ≤ 32 ∨ (xs.drop 4).headD 32 = 40)
  · have eq : ascii "term" ++ xs.drop 4 = xs := by rw [←term.1,List.take_append_drop]
    obtain ⟨t,out⟩ := Word.run (s := s) (w := ascii "term") (rest := xs.drop 4)
      (by unfold Word.Valid; decide) (by rwa [eq]) (by rwa [eq])
      (fun _ tail h => by have := congrArg List.length h; simp at this)
      (term.2.imp_right fun h => ⟨h,diff,rfl⟩)
    have key : t.regs R.key = 244939117 := out.key
    have first : (token xs).headD 0 = 116 := by rw [←eq]; rfl
    refine ⟨t,rule out diff,out.mem,out.regs,out.start,iff_of_true key term,?_,?_,
      fun _ => out.p,?_,?_⟩
    · exact iff_of_false (by omega) (fun e => by rw [e] at first; contradiction)
    · exact iff_of_false (by omega) (fun e => by rw [e] at first; contradiction)
    · omega
    · omega
  · have eq : xs = token xs ++ xs.dropWhile (!space ·) := List.takeWhile_append_dropWhile.symm
    have noterm : token xs ≠ ascii "term" := by
      intro h
      rw [h] at eq
      apply term
      rw [eq]; exact ⟨rfl,.inl (after_token xs)⟩
    have guard : ∀ tail, token xs ≠ ascii "term" ++ 40 :: tail := by
      intro tail h
      rw [h] at eq
      apply term
      rw [eq]; exact ⟨rfl,.inr rfl⟩
    obtain ⟨t,out⟩ := tokenKeyword ok data stop (fun _ => guard)
    have valid := Word.token_valid ok
    have no : t.regs R.key ≠ 244939117 := fun hit => noterm
      ((Word.compare valid (ascii "term") 244939117 (by unfold Word.Valid; decide)
        (by decide) rfl (by decide)).mp (out.key.symm.trans hit))
    have affine : t.regs R.key = 3360490682213 ↔ token xs = ascii "affine" := by
      rw [out.key]
      exact Word.compare valid _ _ (by unfold Word.Valid; decide) (by decide) rfl (by decide)
    have logic : t.regs R.key = 29225514211 ↔ token xs = ascii "logic" := by
      rw [out.key]
      exact Word.compare valid _ _ (by unfold Word.Valid; decide) (by decide) rfl (by decide)
    refine ⟨t,rule out diff,out.mem,out.regs,out.start,iff_of_false no term,affine,logic,
      fun hit => False.elim (no hit),?_,?_⟩
    · intro hit; rw [out.p,affine.mp hit]; rfl
    · intro hit; rw [out.p,logic.mp hit]; rfl

end FormLang.Stage2.ModuleGuest.Root
