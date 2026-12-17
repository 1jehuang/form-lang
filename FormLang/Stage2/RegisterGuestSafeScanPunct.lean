import FormLang.Stage2.RegisterGuestSafeScanTape

/-! A comment advances only in the source window and stops at its latest
possible NUL. The keyword window contains only lowercase names and blanks,
so no numeric, comment or line-feed path can bypass the reserved names. -/
namespace FormLang.Stage2.RegisterGuest.Safety.Lexing

variable {stop : Nat} {s : St}

private theorem skip (b : Live stop 0 s)
    (next : Bounds stop (s.regs R.p+1) (s.regs R.heap) (s.regs R.cursor) 0 s.mem)
    (tail : Restart stop (s.regs R.p+1)) : Guard B.skip s := by
  have := b.max.1
  exact .assign (by reg_bounds) (.jump (tail (Nat.le_refl _) next))

private theorem blank (b : Live stop 0 s)
    (next : Bounds stop (s.regs R.p+1) (s.regs R.heap) (s.regs R.cursor) 0 s.mem)
    (tail : Restart stop (s.regs R.p+1)) : Guard B.whitespace s :=
  .branch ⟨trivial,trivial⟩ (fun _ => skip b next tail) (fun _ =>
    .assign trivial (.label (skip b next tail)))

private theorem lf (b : Live stop 0 s) (lo : 524288 ≤ s.regs R.p) (hi : s.regs R.p < stop)
    (tail : Restart stop (s.regs R.p+1)) : Guard B.line_feed s := by
  have := b.max.2.2
  have next := (b.source lo (Nat.lt_succ_self _) hi).free (by omega)
  refine .branch ⟨trivial,trivial⟩ (fun _ => skip b next tail) ?_
  intro _
  exact .assign (by reg_bounds) (.assign trivial (.assign trivial (.label
    (symbol b lo hi (by decide : 0 < 10) (by decide : 10 ≤ 127) tail))))

private def look (s : St) :=
  setReg (setReg s R.p (s.regs R.p+1)) R.ch (s.mem (s.regs R.p+1))

private theorem comment (decl : DeclCut) (b : Live stop 0 s) (lo : 524288 ≤ s.regs R.p)
    (hi : s.regs R.p < stop) (tail : Restart stop (s.regs R.p+1)) : Guard B.comment s := by
  induction fuel : stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    have := b.max.1
    have next : Live stop 0 (look s) := (b.source lo (Nat.lt_succ_self _) hi).free (by omega)
    have low : 524288 ≤ (look s).regs R.p := Nat.le_trans lo (Nat.le_succ _)
    have again : Restart stop ((look s).regs R.p+1) := tail.later (Nat.le_succ _)
    refine .assign (by reg_bounds) (.assign (by reg_bounds) ?_)
    change Guard (B.comment.drop 2) (look s)
    refine .branch ⟨trivial,trivial⟩ (fun _ => end_text decl next (by omega) again) ?_
    intro nz
    have nonzero : s.mem (s.regs R.p+1) ≠ 0 := of_decide_eq_false nz
    have more : s.regs R.p+1 < stop := by
      by_cases eq : s.regs R.p+1 = stop
      · rw [eq,b.input.zero] at nonzero; contradiction
      · omega
    have line := lf next low more again
    refine .branch ⟨trivial,trivial⟩ (fun _ => line) (fun _ =>
      .branch ⟨trivial,trivial⟩ ?_ (fun _ => .label line))
    intro _
    exact ih (stop - (s.regs R.p + 1)) (by omega) next low more again rfl

/-- In source text every possible non-NUL punctuation or whitespace
continuation is bounded, even when a later parser would refuse it. -/
private theorem source_punct (decl : DeclCut) (b : Live stop 0 s) (lo : 524288 ≤ s.regs R.p)
    (hi : s.regs R.p < stop) (pos : 0 < s.regs R.ch) (ch : s.regs R.ch ≤ 127)
    (tail : Restart stop (s.regs R.p+1)) : Guard (B.punctuation.drop 1) s := by
  have line := lf b lo hi tail
  have ws := blank b ((b.source lo (Nat.lt_succ_self _) hi).free (by omega)) tail
  refine .branch ⟨trivial,trivial⟩ (fun _ => comment decl b lo hi tail) (fun _ => ?_)
  iterate 2 refine .branch ⟨trivial,trivial⟩ (fun _ => line) (fun _ => ?_)
  refine .branch ⟨trivial,trivial⟩ (fun _ => symbol b lo hi pos ch tail) ?_
  intro _
  exact .branch ⟨trivial,trivial⟩ (fun _ => ws) (fun _ =>
    .skip ⟨trivial,trivial⟩ (.skip ⟨trivial,trivial⟩ (.label ws)))

private theorem key_punct (b : Live stop 0 s) (key : Space (s.regs R.p)) (ch : s.regs R.ch = 32)
    (tail : Restart stop (s.regs R.p+1)) : Guard (B.punctuation.drop 1) s := by
  refine .no ⟨trivial,trivial⟩ (decide_eq_false (show s.regs R.ch ≠ 35 by omega)) ?_
  refine .no ⟨trivial,trivial⟩ (decide_eq_false (show s.regs R.ch ≠ 10 by omega)) ?_
  refine .no ⟨trivial,trivial⟩ (decide_eq_false (show s.regs R.ch ≠ 13 by omega)) ?_
  refine .no ⟨trivial,trivial⟩ (decide_eq_false (show ¬s.regs R.ch > 32 by omega)) ?_
  exact .yes ⟨trivial,trivial⟩ (decide_eq_true ch) (blank b (b.space key) tail)

/-- A non-lowercase byte is either a fixed blank, a terminator or a
caller byte already checked by the span loop. -/
private theorem locate (b : Live stop 0 s) (read : s.regs R.ch = s.mem (s.regs R.p))
    (other : ¬(97 ≤ s.regs R.ch ∧ s.regs R.ch ≤ 122)) :
    (Space (s.regs R.p) ∧ s.regs R.ch = 32) ∨
    (5025 ≤ s.regs R.p ∧ s.regs R.ch = 0) ∨
    (524288 ≤ s.regs R.p ∧ s.regs R.p < stop ∧ s.regs R.ch ≤ 127) := by
  rcases b.place with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · by_cases eq : s.regs R.p = 5025
    · rw [eq,b.input.last] at read; exact .inr (.inl ⟨by omega,read⟩)
    · have key := b.input.keys _ lo (by omega)
      rw [← read] at key
      exact .inl (key.resolve_right (fun hit => other hit.2))
  · by_cases eq : s.regs R.p = stop
    · rw [eq,b.input.zero] at read; exact .inr (.inl ⟨by omega,read⟩)
    · exact .inr (.inr ⟨lo,by omega,read ▸ b.input.ascii _ lo (by omega)⟩)

theorem punctuation (decl : DeclCut) (b : Live stop 0 s) (read : s.regs R.ch = s.mem (s.regs R.p))
    (other : ¬(97 ≤ s.regs R.ch ∧ s.regs R.ch ≤ 122)) (tail : Restart stop (s.regs R.p+1)) :
    Guard B.punctuation s := by
  have cases := locate b read other
  refine .branch ⟨trivial,trivial⟩ ?_ ?_
  · intro hit
    have zero : s.regs R.ch = 0 := of_decide_eq_true hit
    exact end_text decl b (by omega) tail
  · intro miss
    have nz : s.regs R.ch ≠ 0 := of_decide_eq_false miss
    rcases cases with ⟨key,ch⟩ | ⟨_,zero⟩ | ⟨lo,hi,ch⟩
    · exact key_punct b key ch tail
    · contradiction
    · exact source_punct decl b lo hi (by omega) ch tail

theorem digits (b : Live stop 0 s) (read : s.regs R.ch = s.mem (s.regs R.p))
    (lo : 48 ≤ s.regs R.ch) (hi : s.regs R.ch ≤ 57) (tail : Restart stop (s.regs R.p+1)) :
    Guard B.numeral s := by
  have cases := locate b read (by omega)
  exact number b (by omega) (by omega) hi tail

end FormLang.Stage2.RegisterGuest.Safety.Lexing
