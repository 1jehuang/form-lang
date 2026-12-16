import FormLang.Stage2.NamedControlParse
import FormLang.Stage2.NamedControlNative

/-!
# Scalar named bytes, labels and executable control flow

`compile_iff` and `translate_iff` use a byte spelling relation, source
limits and label conditions, not a successful parse or backend as input.
`compile_form` links those bytes to exact Form execution (both directions)
and `compile_rv64` to structural translation by the decoded Sys compiler.

Scope: the scalar input to `bootstrap/registers.form`, after any earlier
module normalization and before the terminating NUL. The named assembler
is an algorithm model using full-byte spelling equality. These are not
machine-code proofs of its trie, loop execution or publication protocol.
Vectors, host I/O and finite-word execution of arbitrary emitted user
programs are not included. The fetched compiler starts at the Sys A text.
-/
namespace FormLang.Stage2.NamedControl
open Isa
open NamedScalar (sysA view)
open NamedParse (Bytes)

def Program.code (p : Program) : List Instr := render p.body

/-- Source-level resource and label conditions. The register count is
already part of `Parsed`. A Sys span bound implies all transient position
checks: every statement and atom is at most the final row number. -/
structure Fits (p : Program) : Prop where
  body : ¬ ∀ l ∈ p.body, ∃ x, l = .label x
  limits : ∀ l ∈ p.body, p.names.length + l.need ≤ 27 ∧ l.depth ≤ 16
  distinct : (labels p.body).Nodup
  bound : ∀ x ∈ references p.body, x ∈ labels p.body
  output : (sysA p.code).length ≤ Resource.maxText

def Admitted (xs : Bytes) (p : Program) : Prop := Parsed xs p ∧ Fits p

def compile (xs : Bytes) : Option (List Instr) :=
  (parse xs).bind fun p =>
    (lower p.body).filter fun code => decide ((sysA code).length ≤ Resource.maxText)

/-- The exact decimal output, including the header and no trailing LF. -/
def translate (xs : Bytes) : Option Bytes := (compile xs).map sysA

variable {xs ys : Bytes} {p : Program} {code : List Instr}

theorem Admitted.valid (h : Admitted xs p) : Valid p.body := by
  have room := NamedScalar.pc_bound h.2.output
  rw [Program.code, length_render] at room
  have rows : size p.body ≠ 0 := mt (zero_size _).mp h.2.body
  exact ⟨List.length_pos_iff.mpr h.1.2.1.1, h.1.2.1.2.2.1, by omega, by omega,
    h.2.limits, h.2.distinct, h.2.bound⟩

theorem Admitted.lowered (h : Admitted xs p) : lower p.body = some p.code :=
  lower_iff.mpr ⟨h.valid, rfl⟩

theorem compile_iff : compile xs = some code ↔ ∃ p, Admitted xs p ∧ code = p.code := by
  unfold compile
  simp only [Option.bind_eq_some_iff, parse_iff, Option.filter_eq_some_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨p, parsed, ok, fit⟩
    obtain ⟨valid, rfl⟩ := lower_iff.mp ok
    have nonempty := mt (zero_size p.body).mpr (Nat.ne_of_gt valid.body)
    exact ⟨p, ⟨parsed, nonempty, valid.limits, valid.distinct, valid.bound, fit⟩, rfl⟩
  · rintro ⟨p, h, rfl⟩
    exact ⟨p, h.1, h.lowered, h.2.output⟩

theorem compile_reject : compile xs = none ↔ ¬ ∃ p, Admitted xs p := by
  rw [Option.eq_none_iff_forall_ne_some]
  constructor
  · rintro no ⟨p, h⟩; exact no p.code (compile_iff.mpr ⟨_, h, rfl⟩)
  · intro no code result
    obtain ⟨p, h, _⟩ := compile_iff.mp result
    exact no ⟨p, h⟩

theorem translate_iff : translate xs = some ys ↔ ∃ p, Admitted xs p ∧ ys = sysA p.code := by
  rw [translate, Option.map_eq_some_iff]
  constructor
  · rintro ⟨code, ok, rfl⟩
    obtain ⟨p, h, rfl⟩ := compile_iff.mp ok
    exact ⟨p, h, rfl⟩
  · rintro ⟨p, h, rfl⟩; exact ⟨_, compile_iff.mpr ⟨p, h, rfl⟩, rfl⟩

theorem Parsed.reject (h : Parsed xs p) : compile xs = none ↔ ¬ Fits p := by
  rw [compile_reject]
  constructor
  · exact fun no fit => no ⟨p, h, fit⟩
  · rintro bad ⟨q, parsed, fit⟩
    cases h.unique parsed
    exact bad fit

theorem malformed (bad : ¬ ∃ p, Parsed xs p) : compile xs = none := by
  rw [compile, parse_reject.mpr bad]; rfl

/-- No partial output on an unresolved name, including unreachable jumps. -/
theorem invalid_labels (h : Parsed xs p)
    (bad : ¬(labels p.body).Nodup ∨ ∃ x ∈ references p.body, x ∉ labels p.body) :
    translate xs = none := by
  have no : ¬ Fits p := by
    intro fit
    rcases bad with dup | ⟨x, used, absent⟩
    · exact dup fit.distinct
    · exact absent (fit.bound x used)
  rw [translate, h.reject.mpr no]; rfl

theorem compile_form (h : Admitted xs p) (compiler : MSt) :
    compile xs = some p.code ∧ translate xs = some (sysA p.code) ∧
    Front.parse (sysA p.code) = some (.asm p.code) ∧ FormOutput p.body p.code compiler :=
  ⟨compile_iff.mpr ⟨_, h, rfl⟩, translate_iff.mpr ⟨_, h, rfl⟩, NamedScalar.parse_sysA _,
    sysA_form h.lowered h.2.output compiler⟩

theorem compile_rv64 (h : Admitted xs p) :
    compile xs = some p.code ∧ NativeOutput p.code :=
  ⟨compile_iff.mpr ⟨_, h, rfl⟩, sysA_faithful h.lowered h.2.output⟩

/-- Host file byte input and a complete semantic characterization for
*every* successful compilation. There is no source termination hypothesis. -/
theorem file_sound {data : Artifact.Bytes} (ok : compile (Artifact.codes data) = some code) :
    Artifact.input data = some (Artifact.framed data) ∧
    Artifact.cells (Artifact.framed data) = some (Artifact.codes data ++ [0]) ∧
    ∃ p, Admitted (Artifact.codes data) p ∧ code = p.code ∧ NativeOutput code ∧
      (∀ compiler, FormOutput p.body code compiler) ∧
      ∀ s b c, Path p.body p.body (view p.names.length s) [] b c ↔
        ∃ t, Steps code 0 s code.length t c ∧ view p.names.length t = b := by
  obtain ⟨p, h, rfl⟩ := compile_iff.mp ok
  refine ⟨?_, Artifact.cells_framed _, p, h, rfl, (compile_rv64 h).2,
    sysA_form h.lowered h.2.output, terminates_iff h.lowered⟩
  obtain ⟨pos, span, bytes⟩ := h.1.1
  rw [Artifact.codes, List.length_map] at pos span
  apply ite_eq_left
  refine ⟨pos, span, ?_⟩
  intro mem
  exact Nat.lt_irrefl 0 (bytes _ (List.mem_map_of_mem (f := UInt8.toNat) mem)).1

end FormLang.Stage2.NamedControl
