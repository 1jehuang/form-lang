import FormLang.Stage2.AffineSource

/-! Small kernel regressions for the boundary cases of the live affine guests.
Only the parser examples are reduced. The verdicts use the general theorem
and a symbolic bank or a single counterexample, not 28 computed probes. -/
namespace FormLang.Stage2.AffineSource.Tests
open AffineCheck

private def bytes (s : String) := s.toList.map Char.toNat

private theorem exact_record :
    (parse (bytes "theorem\t9_X:out26=in26+18446744073709551615 + 00000000000000000000\tby\taffine")
      [0,0,18446744073709551615,0,1,26,0,26]).map Frame.words =
    some [2,3,26,0,0,18446744073709551615,0,1,26,0,26,1,26,0,18446744073709551615,0,0] := by
  unfold bytes
  rw [String.toList_ofList]
  decide +kernel

-- VT and FF separate words. Both RHS reads use the old, possibly aliased
-- value of register 26. Doubling 2^63 is allowed to overflow.
private theorem alias :
    accept (bytes "theorem\x0b9_X:out26=in26+in26\x0cby\taffine") [1,26,26,26] = true := by
  refine (accept_iff ..).mpr ⟨⟨[.add 26 26 26], 26, [.input 26, .input 26]⟩,
    (parse_iff ..).mp ?_, ?_⟩
  · unfold bytes
    rw [String.toList_ofList]
    rfl
  · intro x
    simp [run_cons, run_nil, step_add, rhs, Term.eval]

private theorem wrap :
    accept (bytes "theorem wrap:out26=18446744073709551615+1 by affine") [0,26,0,0] = true := by
  refine (accept_iff ..).mpr ⟨⟨[.li 26 0], 26, [.lit 18446744073709551615, .lit 1]⟩,
    (parse_iff ..).mp ?_, ?_⟩
  · unfold bytes
    rw [String.toList_ofList]
    rfl
  · intro x
    simp [run_cons, run_nil, step_li, rhs, Term.eval]

-- A well-formed false equation is framed and then rejected, not a parse error.
private theorem missing_summand :
    accept (bytes "theorem missing:out26=in26 by affine") [1,26,26,26] = false := by
  have h : parse (bytes "theorem missing:out26=in26 by affine") [1,26,26,26] =
      some ⟨[.add 26 26 26], 26, [.input 26]⟩ := by
    unfold bytes
    rw [String.toList_ofList]
    rfl
  rw [accept, h]
  apply Bool.eq_false_iff.mpr
  intro accepted
  have bad := (check_iff_equation h).mp accepted (point 26)
  simp [run_cons, run_nil, step_add, rhs, Term.eval, point] at bad
  exact bad rfl

private theorem malformed_text :
    ["theoremt:out2=0 by affine", "theorem t:out2=0by affine", "theorem t:out2=0 by affine ",
     "theorem t:out2=0 by affine\x00", "theorem\nt:out2=0 by affine", "theorem a-b:out2=0 by affine",
     "theorem t:out002=0 by affine", "theorem t:out2=in27 by affine", "theorem t:out2=1+ by affine",
     "theorem t:out2=18446744073709551616 by affine", "theorem t:out2=000000000000000000000 by affine"].all
      (fun s => (parse (bytes s) [1,2,0,1]).isNone) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, bytes]
  repeat rw [String.toList_ofList]
  decide +kernel

private theorem malformed_image :
    [[], [0,0,0], [0,0,0,0,0], [0,0,0,1], [0,0,18446744073709551616,0], [1,0,0,27], [2,0,0,0]].all
      (fun img => (parse (bytes "theorem t:out0=0 by affine") img).isNone) = true := by
  unfold bytes
  rw [String.toList_ofList]
  decide +kernel

end FormLang.Stage2.AffineSource.Tests
