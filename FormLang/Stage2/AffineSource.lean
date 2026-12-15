import FormLang.Stage2.AffineSourceText

/-! Exact stripped affine source and ISA to `bootstrap/affine.form` frames.

This models the *acceptance and publication* algorithm in `affine_source.form`,
not the execution of its compiled parser or the driver's memory copies. Input
is NUL-free payload bytes and the original sequence of unsigned ISA words.
The model uses the canonical decoder to enforce the instruction checks, not
`Isa.decodeAll` (which by itself would ignore a nonzero load padding word).
- Reordering the independent text and opcode checks does not model which
  diagnostic is reported on an error.
- The result is about 64-bit modular sums. In particular an accepted literal
  never wraps on input, but the execution and the claimed sum may wrap. -/
namespace FormLang.Stage2.AffineSource
open AffineCheck

abbrev Span (image : List Nat) : Prop :=
  0 < image.length ∧ image.length ≤ 524288 ∧ image.length % 4 = 0

/-- The candidate publication: three header words, the *unchanged* image,
then exactly two words per term. -/
def record (image : List Nat) (out : Reg) (terms : List Term) : List Nat :=
  image.length / 4 :: terms.length :: out.val :: (image ++ terms.flatMap Term.words)

def parse (text image : List Nat) : Option Frame :=
  if Span image then do
    let (out, terms) ← readEquation text
    decodeFrame (record image out terms)
  else none

/-- Independent specification: the statement derives from the actual text,
and the exact ISA consists entirely of canonical bounded `L` and `P` records.
There is no check result, decoder result or execution premise. -/
structure Source (text image : List Nat) (f : Frame) : Prop where
  equation : Equation text f.out f.terms
  nonempty : 0 < f.code.length
  limit : f.code.length ≤ 131072
  image_eq : image = Isa.assemble (f.code.map Op.instr)

theorem Source.span {text image f} (h : Source text image f) : Span image := by
  have := h.nonempty
  have := h.limit
  rw [Span, h.image_eq, Isa.assemble_length, List.length_map]
  omega

theorem Source.bounded {text image f} (h : Source text image f) : f.Bounded := by
  obtain ⟨pos, len⟩ := h.equation.count
  have := h.equation.1.limit
  exact ⟨h.nonempty, h.limit, pos, by omega⟩

private theorem record_eq {f : Frame} {image} (img : image = Isa.assemble (f.code.map Op.instr)) :
    record image f.out f.terms = f.words := by
  rw [record, Frame.words, img, Isa.assemble_length, List.length_map]
  congr 1
  omega

/-- No truncation, ignored padding, or confusion between image and term
records is possible. Alignment fixes the split point. Decoding that *same*
record with the recovered code proves equality of the ordered term lists. -/
theorem decode_record_iff {image out terms f} (span : Span image) :
    decodeFrame (record image out terms) = some f ↔
      f.Bounded ∧ image = Isa.assemble (f.code.map Op.instr) ∧ out = f.out ∧ terms = f.terms := by
  constructor
  · intro decoded
    obtain ⟨bounds, eq⟩ := (decodeFrame_iff ..).mp decoded
    simp only [record, Frame.words, List.cons.injEq] at eq
    obtain ⟨n, m, _, body⟩ := eq
    have len : (Isa.assemble (f.code.map Op.instr)).length = image.length := by
      rw [Isa.assemble_length, List.length_map]
      unfold Span at span
      omega
    have img := congrArg (List.take image.length) body
    rw [List.take_left, List.take_left' len] at img
    let g : Frame := ⟨f.code, out, terms⟩
    have gb : g.Bounded := ⟨bounds.1, bounds.2.1, m.symm ▸ bounds.2.2⟩
    have other := (decodeFrame_iff (record image out terms) g).mpr ⟨gb, record_eq (f := g) img⟩
    have same := Option.some.inj (other.symm.trans decoded)
    exact ⟨bounds, img, congrArg Frame.out same, congrArg Frame.terms same⟩
  · rintro ⟨bounds, img, rfl, rfl⟩
    exact (decodeFrame_iff ..).mpr ⟨bounds, record_eq img⟩

/-- Both directions hold for arbitrary natural lists, not just known-good
input. This includes the byte, token, decimal, term and image span bounds. -/
theorem parse_iff (text image : List Nat) (f : Frame) :
    parse text image = some f ↔ Source text image f := by
  constructor
  · intro h
    unfold parse at h
    split at h <;> try contradiction
    rename_i span
    obtain ⟨⟨out, terms⟩, read, decoded⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bounds, img, rfl, rfl⟩ := (decode_record_iff span).mp decoded
    exact ⟨(readEquation_iff ..).mp read, bounds.1, bounds.2.1, img⟩
  · intro src
    rw [parse, ite_eq_left src.span, (readEquation_iff ..).mpr src.equation]
    exact (decode_record_iff src.span).mpr ⟨src.bounded, src.image_eq, rfl, rfl⟩

theorem parse_none_iff (text image : List Nat) :
    parse text image = none ↔ ¬∃ f, Source text image f := by
  simp only [← parse_iff]
  cases parse text image <;> simp

theorem reject_span {text image} (bad : ¬Span image ∨ ¬Line text) : parse text image = none := by
  rw [parse_none_iff]
  rintro ⟨_, src⟩
  exact bad.elim (· src.span) (· src.equation.1)

theorem bounded {text image f} (h : parse text image = some f) : f.Bounded :=
  ((parse_iff ..).mp h).bounded

theorem exact_image {text image f} (h : parse text image = some f) :
    image = Isa.assemble (f.code.map Op.instr) := ((parse_iff ..).mp h).image_eq

theorem decoded {text image f} (h : parse text image = some f) : decodeFrame f.words = some f :=
  (decodeFrame_iff ..).mpr ⟨bounded h, rfl⟩

theorem decode_image {text image f} (h : parse text image = some f) :
    Isa.decodeAll image = some (f.code.map Op.instr) := by
  rw [exact_image h, Isa.decode_assemble]

theorem term_count {text image f} (h : parse text image = some f) :
    0 < f.terms.length ∧ f.terms.length ≤ text.length := by
  have := ((parse_iff ..).mp h).equation.count
  omega

private theorem terms_length (terms : List Term) :
    (terms.flatMap Term.words).length = 2 * terms.length := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp only [List.flatMap_cons, List.length_append, Term.words, List.length_cons,
      List.length_nil, ih] <;> omega

/-- The affine frame guards in `bootstrap/proofs.form`: exact instruction
span, exact term count and no unaccounted trailing words. -/
theorem publication {text image f} (h : parse text image = some f) :
    4 * f.code.length = image.length ∧ (f.words.drop 3).take image.length = image ∧
    f.words.length = 3 + image.length + 2 * f.terms.length ∧
    f.words.length ≤ 3 + image.length + 2 * text.length := by
  have len : 4 * f.code.length = image.length := by
    rw [exact_image h, Isa.assemble_length, List.length_map]
  have := term_count h
  rw [← record_eq (exact_image h), record]
  simp only [List.drop_succ_cons, List.drop_zero, List.take_left, List.length_cons,
    List.length_append, terms_length]
  exact ⟨len, trivial, by omega, by omega⟩

/-- The checker decision directly on payload bytes and ISA words. -/
def accept (text image : List Nat) : Bool :=
  match parse text image with
  | some f => checkFrame f.words
  | none => false

theorem check_iff_equation {text image f} (h : parse text image = some f) :
    checkFrame f.words = true ↔ ∀ x, run f.code x f.out = rhs f.terms x := by
  rw [checkFrame, decoded h]
  exact check_iff ..

/-- Acceptance is equivalent to a genuine source derivation whose equality
holds on every initial bank. Destinations may alias either or both inputs.
Both sums are modulo 2^64, with no range assumptions on intermediate values. -/
theorem accept_iff (text image : List Nat) :
    accept text image = true ↔ ∃ f, Source text image f ∧
      ∀ x, run f.code x f.out = rhs f.terms x := by
  simp only [← parse_iff]
  unfold accept
  cases h : parse text image with
  | none => simp
  | some f => simp [check_iff_equation h]

end FormLang.Stage2.AffineSource
