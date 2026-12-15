import FormLang.Stage2.AffineSource
import FormLang.Stage2.AffineGuest

/-! Compose the byte/ISA model with the checked-in `bootstrap/affine.form`
checker and the checked program. The `At` hypotheses describe staging of
exactly the frame, not scratch initialization or the outcome of any run.
They do not verify the transport, the compiled `affine_source.form` parser,
ELF loading, or hardware execution. -/
namespace FormLang.Stage2.AffineSource
open Isa SelfHost SelfHost.Stage1 AffineCheck

/-- The terminating NUL lies below token scratch. The pairs fit before the
parser publication area. The host save area and the (fresh) checker's input
window both fit the whole published frame. All offsets here are in words. -/
theorem layout {text image f} (h : parse text image = some f) :
    524289 + image.length + text.length < 1200000 ∧
    1200000 + 2 * (tokenize text).length ≤ 2097152 ∧
    4000000 + f.words.length < 6000000 ∧
    524288 + f.words.length ≤ AffineGuest.window := by
  have src := (parse_iff ..).mp h
  have := src.span.2.1
  have := src.equation.1.limit
  have := ((tokenize_iff text _).mp rfl).length_le
  have := (publication h).2.2.2
  unfold AffineGuest.window
  omega

/-- The actual checker terminates, preserves the staged words, and produces
exactly the source-level decision, also when the parsed statement is false. -/
theorem run_checker {text image f} {s : MSt} (h : parse text image = some f)
    (input : At s.mem 524288 f.words) :
    ∃ p t, Front.parse AffineGuest.text = some p ∧ AffineGuest.Exec p s t ∧
      At t.mem 524288 f.words ∧ t.mem 524287 = (accept text image).toNat := by
  rw [accept, h]
  exact AffineGuest.run_source (decoded h) input

/-- An accepting execution of the parsed checker source is necessary and
sufficient for the parsed equality on **all** initial 27-register banks. -/
theorem verdict_iff {text image f} {s : MSt} (h : parse text image = some f)
    (input : At s.mem 524288 f.words) :
    (∃ p t, Front.parse AffineGuest.text = some p ∧ AffineGuest.Exec p s t ∧ t.mem 524287 = 1) ↔
      ∀ x, run f.code x f.out = rhs f.terms x :=
  (AffineGuest.verdict_iff (bounded h) input).trans (check_iff_equation h)

/-- No successful parse is assumed here. Malformed bytes or instructions,
a different staged record, or a false equation cannot certify this pair. -/
theorem staged_iff (text image : List Nat) (s : MSt) :
    (∃ f p t, parse text image = some f ∧ At s.mem 524288 f.words ∧
      Front.parse AffineGuest.text = some p ∧ AffineGuest.Exec p s t ∧ t.mem 524287 = 1) ↔
    ∃ f, Source text image f ∧ At s.mem 524288 f.words ∧
      ∀ x, run f.code x f.out = rhs f.terms x := by
  constructor
  · rintro ⟨f, p, t, h, input, run⟩
    exact ⟨f, (parse_iff ..).mp h, input, (verdict_iff h input).mp ⟨p, t, run⟩⟩
  · rintro ⟨f, src, input, eq⟩
    have h := (parse_iff ..).mpr src
    obtain ⟨p, t, run⟩ := (verdict_iff h input).mpr eq
    exact ⟨f, p, t, h, input, run⟩

open Backend.Rv64

/-- A single lowering of the checker works for all successfully parsed
records. The semantic equivalence concerns the real verdict word at the
translated byte address, including overflow and aliased registers. -/
theorem checker_rv64 :
    ∃ P pc, lowerA (compile AffineGuest.program) = .ok P ∧
      Reloc.words (compile AffineGuest.program) = .ok (P.map RInstr.encode) ∧
      fetchR P pc = some .ecall ∧
      ∀ {text image f} {s : MSt} {gp x}, parse text image = some f →
        At s.mem 524288 f.words → Rel gp AffineGuest.window s x →
        ∃ y n, RSteps P 0 x pc y n ∧
          y.mem (gp + 8 * 524287) = (accept text image).toNat ∧
          (y.mem (gp + 8 * 524287) = 1 ↔ ∀ b, run f.code b f.out = rhs f.terms b) := by
  obtain ⟨P, pc, lower, words, halt, sim⟩ := AffineGuest.run_rv64
  refine ⟨P, pc, lower, words, halt, ?_⟩
  intro text image f s gp x h input rel
  obtain ⟨y, n, steps, bit⟩ := sim (bounded h) input rel
  refine ⟨y, n, steps, by rw [accept, h]; exact bit, ?_⟩
  rw [bit, Bool.toNat_eq_one, check_iff_equation h]

/-- The other run is of the *submitted ISA*. Its exact image decodes to
this lowering, which reaches ECALL with the source RHS in the specified
output register for every matching input bank. -/
theorem accepted_rv64 {text image} (ok : accept text image = true) :
    ∃ f, Source text image f ∧ Isa.decodeAll image = some (f.code.map Op.instr) ∧
      ∃ body : List RInstr, lowerA (f.code.map Op.instr) = .ok (body ++ [.ecall]) ∧
        Reloc.words (f.code.map Op.instr) = .ok ((body ++ [RInstr.ecall]).map RInstr.encode) ∧
        ∀ (x : Bank) (s : RSt), Matches x s → ∃ t : RSt,
          RSteps (body ++ [.ecall]) 0 s body.length t body.length ∧
          t.rd (5 + f.out.val) = (rhs f.terms x).toNat := by
  unfold accept at ok
  split at ok <;> try contradiction
  rename_i f parsed
  obtain ⟨g, gb, eq, _, sim⟩ := checkFrame_rv64 ok
  have same := Option.some.inj ((decoded parsed).symm.trans ((decodeFrame_iff ..).mpr ⟨gb,eq⟩))
  subst g
  exact ⟨f, (parse_iff ..).mp parsed, decode_image parsed, sim⟩

end FormLang.Stage2.AffineSource
