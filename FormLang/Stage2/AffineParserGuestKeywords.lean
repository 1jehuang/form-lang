import FormLang.Stage2.AffineParserGuestTable

/-!
# Declaration guards of `bootstrap/affine_source.form`

Run from the first keyword test to the start of the destination parser.
The scanner's rows supply spans, not the spelling of any word. In particular
the name loop must accept every character, and the two single-byte tests
rely on the scanner's isolation of punctuation.
-/
namespace FormLang.Stage2.AffineParserGuest
open AffineSource SelfHost SelfHost.Stage1

def Keywords (kw name colon eq bw aw : Token) : Prop :=
  kw = theoremWord ∧ ValidName name ∧ colon = [58] ∧ eq = [61] ∧
  bw = byWord ∧ aw = affineWord

namespace Keywords

variable {s : St} {p q : Cursor} {w : Token}

/-- A run of read-only tests with a common failure edge. -/
private def Guards (s : St) (p q : Cursor) (ok : Prop) : Prop :=
  (Run p s B.halt s ∧ ¬ok) ∨ (Run p s q s ∧ ok)

private theorem Guards.done : Guards s p p True := .inr ⟨.refl, trivial⟩

private theorem Guards.iff {a b : Prop} (path : Guards s p q a) (eq : a ↔ b) :
    Guards s p q b := by rw [← eq]; exact path

private theorem Guards.halt {a : NamedControl.Test 16} {ok : Prop} (rest : Guards s p q ok) :
    Guards s (.branch a Label.halt.bytes :: p) q (a.holds s = false ∧ ok) := by
  cases hit : a.holds s with
  | true => exact .inl ⟨.yes hit .refl, fun h => Bool.noConfusion h.1⟩
  | false =>
    rcases rest with ⟨halt, bad⟩ | ⟨run, good⟩
    · exact .inl ⟨.no hit halt, fun h => bad h.2⟩
    · exact .inr ⟨.no hit run, rfl, good⟩

private theorem Guards.letter {a : NamedControl.Test 16} {ok : Prop}
    (rest : Guards s p B.letter ok) :
    Guards s (.branch a Label.letter.bytes :: p) B.letter (a.holds s = true ∨ ok) := by
  cases hit : a.holds s with
  | true => exact .inr ⟨.yes hit .refl, .inl rfl⟩
  | false =>
    rcases rest with ⟨halt, bad⟩ | ⟨run, good⟩
    · exact .inl ⟨.no hit halt, fun h => bad (h.resolve_left Bool.false_ne_true)⟩
    · exact .inr ⟨.no hit run, .inr good⟩

private theorem Guards.test {x y : NamedScalar.Expr 16 true} {ok : Prop}
    (rest : Guards s p q ok) : Guards s (.branch ⟨x, .ne, y⟩ Label.halt.bytes :: p) q
      (x.eval s = y.eval s ∧ ok) := by
  refine Guards.iff (.halt rest) ?_
  change (decide (x.eval s ≠ y.eval s) = false ∧ ok) ↔ _
  simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not]

/-- Checking the stop pointer is essential: reading matching bytes alone
would accept a prefix or read past a short token. -/
private theorem spells {m : Mem} {i a : Nat} (row : Located m i w) (start : m i = a)
    (word : Token) : w = word ↔ m (i+1) = a + word.length ∧ At m a word := by
  subst a
  constructor
  · rintro rfl
    exact ⟨row.stop, row.data⟩
  · rintro ⟨stop, data⟩
    apply List.ext_getElem (Nat.add_left_cancel (row.stop.symm.trans stop))
    intro j jw jword
    exact (row.data j jw).symm.trans (data j jword)

private theorem firstWord (row : Located s.mem (s.regs R.first) w)
    (start : s.mem (s.regs R.first) = s.regs R.text) :
    Guards s B.theoremToken B.ending (w = theoremWord) := by
  rw [spells row start theoremWord]
  simp only [theoremWord, At_cons, At_nil]
  exact .test (.test (.test (.test (.test (.test (.test (.test .done)))))))

private theorem byToken (row : Located s.mem (s.regs R.tail) w)
    (start : s.mem (s.regs R.tail) = s.regs R.p) :
    Guards s B.byToken B.affineStart (w = byWord) := by
  rw [spells row start byWord]
  simp only [byWord, At_cons, At_nil]
  exact .test (.test (.test .done))

private theorem affineToken (row : Located s.mem (s.regs R.tail+2) w)
    (start : s.mem (s.regs R.tail+2) = s.regs R.p) :
    Guards s B.affineToken B.nameStart (w = affineWord) := by
  rw [spells row start affineWord]
  simp only [affineWord, At_cons, At_nil]
  exact .test (.test (.test (.test (.test (.test (.test .done))))))

/-- Underscore, decimal and uppercase cases jump straight to `letter`.
Only the final lowercase case falls through the label. -/
private theorem character (s : St) : Guards s (B.name.drop 1) B.letter (NameChar (s.regs R.ch)) := by
  have fall : Guards s (.label Label.letter.bytes :: B.letter) B.letter True :=
    .inr ⟨.label .refl, trivial⟩
  refine Guards.iff (.letter (.halt (.letter (.halt (.letter (.halt (.halt fall))))))) ?_
  simp only [NamedControl.Test.holds, NamedControl.Cmp.holds, decide_eq_true_eq,
    decide_eq_false_iff_not, and_true, NameChar]
  let c := s.regs R.ch
  change (c = 95 ∨ ¬c < 48 ∧ (c ≤ 57 ∨ ¬c < 65 ∧
    (c ≤ 90 ∨ ¬c < 97 ∧ ¬c > 122))) ↔ _
  omega

private structure Saved (s t : St) : Prop where
  mem : t.mem = s.mem
  first : t.regs R.first = s.regs R.first
  count : t.regs R.count = s.regs R.count
  out : t.regs R.out = s.regs R.out
  tail : t.regs R.tail = s.regs R.tail

private def namePC : Token → Cursor
  | [] => B.punctuation
  | _ :: _ => B.name

private theorem advance (stop : s.mem (s.regs R.first+3) = s.regs R.p + 1 + w.length) :
    Run B.letter s (namePC w) (setReg s R.p (s.regs R.p+1)) := by
  cases w with
  | nil =>
    have done : ¬s.regs R.p + 1 < s.mem (s.regs R.first+3) := by simp [stop]
    exact .assign (.no (decide_eq_false done) .refl)
  | cons c cs =>
    have more : s.regs R.p + 1 < s.mem (s.regs R.first+3) := by
      rw [stop, List.length_cons]; omega
    exact .assign (.yes (decide_eq_true more) .refl)

/-- The remaining part of the span, including the empty suffix reached
after the last increment. The loop reads the stop address from the table. -/
private theorem nameLoop (zero : s.mem 524287 = 0) (data : At s.mem (s.regs R.p) w)
    (stop : s.mem (s.regs R.first+3) = s.regs R.p + w.length) :
    (Rejected (namePC w) s ∧ ¬∀ c ∈ w, NameChar c) ∨
    ((∀ c ∈ w, NameChar c) ∧ ∃ t, Run (namePC w) s B.punctuation t ∧ Saved s t) := by
  induction w generalizing s with
  | nil => exact .inr ⟨by simp, s, .refl, rfl, rfl, rfl, rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨head, rest⟩ := At_cons.mp data
    subst c
    rw [List.forall_mem_cons]
    let u := setReg s R.ch (s.mem (s.regs R.p))
    have read : Run B.name s (B.name.drop 1) u := .assign .refl
    rcases character u with ⟨halt, bad⟩ | ⟨letter, good⟩
    · exact .inl ⟨⟨u, read.trans halt, zero⟩, fun h => bad h.1⟩
    let v := setReg u R.p (s.regs R.p+1)
    have next : s.mem (s.regs R.first+3) = s.regs R.p + 1 + cs.length := by
      rw [List.length_cons] at stop; omega
    have step : Run B.name s (namePC cs) v := read.trans (letter.trans (advance next))
    rcases ih (s := v) zero rest next with ⟨halt, bad⟩ | ⟨ok, t, path, keep⟩
    · exact .inl ⟨step.reject halt, fun h => bad h.2⟩
    · exact .inr ⟨⟨good, ok⟩, t, step.trans path, keep.mem, keep.first, keep.count,
        keep.out, keep.tail⟩

private theorem nameStart (zero : s.mem 524287 = 0)
    (row : Located s.mem (s.regs R.first+2) w) :
    (Rejected B.nameStart s ∧ ¬ValidName w) ∨
    (ValidName w ∧ ∃ t, Run B.nameStart s B.punctuation t ∧ Saved s t) := by
  let u := setReg s R.p (s.mem (s.regs R.first+2))
  have init : Run B.nameStart s (namePC w) u := by
    cases w with
    | nil => exact (row.ne rfl).elim
    | cons => exact .assign (.label .refl)
  rcases nameLoop (s := u) zero row.data row.stop with ⟨halt, bad⟩ | ⟨ok, t, path, keep⟩
  · exact .inl ⟨init.reject halt, fun h => bad h.2⟩
  · exact .inr ⟨⟨row.ne, ok⟩, t, init.trans path, keep.mem, keep.first, keep.count,
      keep.out, keep.tail⟩

private theorem punctuation {colon eq : Token}
    (left : Located s.mem (s.regs R.first+4) colon)
    (right : Located s.mem (s.regs R.first+8) eq) :
    Guards s B.punctuation B.destination (colon = [58] ∧ eq = [61]) := by
  rw [← and_true (eq = [61]), ← left.mark (c := 58) (by decide),
    ← right.mark (c := 61) (by decide)]
  exact .test (.test .done)

end Keywords

open Keywords

/-- After the trim checks, the three whole words, the name and both marks
determine whether the guest halts or hands off to `destination`. Neither
the destination token nor any part of the RHS has been validated yet. -/
theorem keyword_run {s : St} {kw name colon dest eq bw aw : Token} {rhs : List Token}
    (zero : s.mem 524287 = 0)
    (rows : Rows s.mem (s.regs R.first) (kw :: name :: colon :: dest :: eq :: (rhs ++ [bw,aw])))
    (front : s.mem (s.regs R.first) = s.regs R.text)
    (stop : s.regs R.tok = s.regs R.first + 10 + 2*rhs.length + 4) :
    (Rejected B.theoremToken s ∧ ¬Keywords kw name colon eq bw aw) ∨
    (Keywords kw name colon eq bw aw ∧ ∃ t, Run B.theoremToken s B.destination t ∧
      t.mem = s.mem ∧ t.regs R.first = s.regs R.first ∧ t.regs R.count = s.regs R.count ∧
      t.regs R.out = s.regs R.out ∧ t.regs R.tail = s.regs R.first + 10 + 2*rhs.length) := by
  rcases firstWord rows.1 front with ⟨halt, bad⟩ | ⟨head, theoremOk⟩
  · exact .inl ⟨⟨s, halt, zero⟩, fun h => bad h.1⟩
  let b := setReg (setReg s R.tail (s.regs R.tok - 4)) R.p (s.mem (s.regs R.tok - 4))
  have byStart : Run B.theoremToken s B.byToken b := head.trans (.assign (.assign .refl))
  have tail : b.regs R.tail = s.regs R.first + 10 + 2*rhs.length := by
    change s.regs R.tok - 4 = _
    rw [stop, Nat.add_sub_cancel]
  have suffix : Rows b.mem (b.regs R.tail) [bw,aw] := by
    rw [tail]
    exact (Rows.append.mp rows.2.2.2.2.2).2
  rcases byToken (s := b) suffix.1 rfl with ⟨halt, bad⟩ | ⟨byPath, byOk⟩
  · exact .inl ⟨⟨b, byStart.trans halt, zero⟩, fun h => bad h.2.2.2.2.1⟩
  let a := setReg b R.p (b.mem (b.regs R.tail+2))
  have affineStart : Run B.theoremToken s B.affineToken a :=
    byStart.trans (byPath.trans (.assign .refl))
  rcases affineToken (s := a) suffix.2.1 rfl with ⟨halt, bad⟩ | ⟨affinePath, affineOk⟩
  · exact .inl ⟨⟨a, affineStart.trans halt, zero⟩, fun h => bad h.2.2.2.2.2⟩
  have words := affineStart.trans affinePath
  rcases nameStart (s := a) zero rows.2.1 with ⟨halt, bad⟩ | ⟨nameOk, t, namePath, keep⟩
  · exact .inl ⟨words.reject halt, fun h => bad h.2.1⟩
  have marks : Guards t B.punctuation B.destination (colon = [58] ∧ eq = [61]) := by
    apply punctuation
    · rw [keep.mem, keep.first]; exact rows.2.2.1
    · rw [keep.mem, keep.first]; exact rows.2.2.2.2.1
  have checked := words.trans namePath
  rcases marks with ⟨halt, bad⟩ | ⟨path, left, right⟩
  · exact .inl ⟨⟨t, checked.trans halt, by rw [keep.mem]; exact zero⟩,
      fun h => bad ⟨h.2.2.1, h.2.2.2.1⟩⟩
  · exact .inr ⟨⟨theoremOk, nameOk, left, right, byOk, affineOk⟩, t, checked.trans path,
      keep.mem, keep.first, keep.count, keep.out, keep.tail.trans tail⟩

end FormLang.Stage2.AffineParserGuest
