import FormLang.Stage2.NamedParseRender
import FormLang.Stage2.NamedScalar

/-!
# From named scalar bytes to validated Sys A and the compiler handoff

`compile_iff` and `compile_reject` cover whole inputs, not just a prefix or
a pre-resolved program. The grammar is one `registers` row, then scalar
assignments and stores with names, unsigned words, nested loads and `+`/`-`.
Both byte spans, declaration bounds, scratch and frame depth are checked.

This models the algorithm of `bootstrap/registers.form`, not execution of
its guest code, physical trie or buffers. Name equality is full byte equality.
The bytes here are the assembler input, excluding its trailing sentinel.
In particular `imports.form` can remove a comment *before* that span check.
Out of scope: module normalization, labels, jumps, vectors, proof extraction,
host I/O and running the resulting application on a wrapping machine. The
fetched and native compiler theorems start at the generated Sys text, not
at the named input.
-/
namespace FormLang.Stage2.NamedParse
open Isa NamedScalar

def Program.code (p : Program) : List Instr :=
  (p.body.flatMap (·.expand.code)).map Instr.basic

def Program.Fits (p : Program) : Prop :=
  (∀ l ∈ p.body, p.names.length + l.need ≤ 27 ∧ l.depth ≤ 16) ∧
  (sysA p.code).length ≤ Resource.maxText

def Admitted (xs : Bytes) (p : Program) : Prop := Parsed xs p ∧ p.Fits

/-- Reorder the local resource checks to the end. `pc_bounds` below
justifies not performing a separate PC check for every statement and atom. -/
def compile (xs : Bytes) : Option (List Instr) :=
  (parse xs).bind fun p =>
    (lower p.body).filter fun code => decide ((sysA code).length ≤ Resource.maxText)

variable {xs : Bytes} {p : Program} {code : List Instr}

theorem Admitted.lowered (ok : Admitted xs p) : lower p.body = some p.code := by
  obtain ⟨⟨nonempty, table⟩, lines⟩ := ok.1.2.1
  exact lower_iff.mpr ⟨List.length_pos_iff.mpr nonempty, table.2.1, lines, ok.2.1, rfl⟩

/-- Exact characterization without a successful named parser, register
assignment, scratch admission or Sys parse as a premise. -/
theorem compile_iff (xs : Bytes) (code : List Instr) :
    compile xs = some code ↔ ∃ p, Admitted xs p ∧ code = p.code := by
  unfold compile
  simp only [Option.bind_eq_some_iff, parse_iff, Option.filter_eq_some_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨p, parsed, out, fit⟩
    obtain ⟨_, _, _, limits, rfl⟩ := lower_iff.mp out
    exact ⟨p, ⟨parsed, limits, fit⟩, rfl⟩
  · rintro ⟨p, ok, rfl⟩
    exact ⟨p, ok.1, ok.lowered, ok.2.2⟩

theorem compile_reject (xs : Bytes) : compile xs = none ↔ ¬ ∃ p, Admitted xs p := by
  rw [Option.eq_none_iff_forall_ne_some]
  constructor
  · rintro h ⟨p, ok⟩
    exact h p.code ((compile_iff _ _).mpr ⟨p, ok, rfl⟩)
  · intro h code result
    obtain ⟨p, ok, _⟩ := (compile_iff _ _).mp result
    exact h ⟨p, ok⟩

theorem malformed (bad : parse xs = none) : compile xs = none := by
  rw [compile, bad]; rfl

theorem span_reject (bad : ¬Span xs) : compile xs = none := by
  apply (compile_reject _).mpr
  rintro ⟨_, ok⟩
  exact bad ok.1.1

/-- Once the syntax and names are valid, exactly a resource violation
prevents output. This includes an overlong generated Sys block even if the
input itself fits, and an unavailable scratch slot on the final write. -/
theorem Parsed.reject (ok : Parsed xs p) : compile xs = none ↔ ¬p.Fits := by
  rw [compile_reject]
  constructor
  · exact fun h fit => h ⟨p, ok, fit⟩
  · rintro h ⟨q, parsed, fit⟩
    cases ok.unique parsed
    exact h fit

theorem admitted_text (valid : p.Valid) (input : p.text.length ≤ 131072) (fit : p.Fits) :
    Admitted p.text p := ⟨(parse_iff _ _).mp (parse_text valid input), fit⟩

private theorem emits {n : Nat} (l : Line n) : l.expand.code ≠ [] := by
  cases l with
  | assign d e => cases e <;> simp [Line.expand, Expr.expand]
  | store => simp [Line.expand]

/-- `finish` sees at least one emitted row. Every cursor at a row boundary,
including the cursor just past the end, passes the PC test. -/
theorem pc_bounds (ok : Admitted xs p) :
    10000 < 10000 + 4 * p.code.length ∧
    ∀ k ≤ p.code.length, 10000 + 4 * k < 75536 := by
  have pos : 0 < p.code.length := by
    obtain ⟨l, mem⟩ := List.exists_mem_of_ne_nil _ ok.1.2.1.2
    rw [List.length_pos_iff, Program.code, ne_eq, List.map_eq_nil_iff, List.flatMap_eq_nil_iff]
    exact fun h => emits l (h l mem)
  have bound := NamedScalar.pc_bound ok.2.2
  constructor
  · omega
  · intro k hk; omega

/-- The input bound agrees with the actual zero-extended byte cell format.
For every successful file input, all names, memory and the exact source cost
have the `NamedScalar` semantics. The one-based field reads the corresponding
named result, not a scratch register. -/
theorem file_sound {data : Artifact.Bytes} (ok : compile (Artifact.codes data) = some code)
    (s : MSt) :
    Artifact.input data = some (Artifact.framed data) ∧
    Artifact.cells (Artifact.framed data) = some (Artifact.codes data ++ [0]) ∧
    ∃ p t, Admitted (Artifact.codes data) p ∧ code = p.code ∧
      Steps code 0 s code.length t (NamedScalar.cost p.body) ∧ Post p.body s t ∧
      ∀ i : Fin p.names.length, t.regs (field p.names (p.names.get i) - 1) =
        (NamedScalar.eval p.body (view p.names.length s)).regs i := by
  obtain ⟨p, accepted, rfl⟩ := (compile_iff _ _).mp ok
  obtain ⟨t, run, post⟩ := lower_correct accepted.lowered s
  refine ⟨?_, Artifact.cells_framed _, p, t, accepted, rfl, run, post, ?_⟩
  · obtain ⟨pos, bound, ascii⟩ := accepted.1.1
    rw [Artifact.codes, List.length_map] at pos bound
    apply ite_eq_left
    refine ⟨pos, bound, ?_⟩
    intro h
    exact Nat.lt_irrefl 0 (ascii _ (List.mem_map_of_mem (f := UInt8.toNat) h)).1
  · intro i
    rw [(field_home accepted.1.2.1.1.2 i).1, Nat.add_sub_cancel, ← post.result]
    rfl

open Front NativeBootstrap SelfHost

/-- For *the same* named spelling, the fetched Sys compiler consumes the
generated text and its output bytes decode and run with the specified cost
and named state. The two machine states may be chosen independently. -/
theorem compile_form (ok : Admitted xs p) (compiler s : MSt) (base : Nat) :
    compile xs = some p.code ∧
    let input := {compiler with mem := loadImg compiler.mem TXT (sysA p.code ++ [0])}
    ∃ out c t, FetchRun input entryPC out c ∧ out.mem LENW = OUT + 4 * p.code.length ∧
      let count := out.mem LENW - OUT
      let bytes := Artifact.dump out.mem count
      let ws := HostPacking.unpack 8 bytes count
      bytes.length = 32 * p.code.length ∧ decodeAll ws = some p.code ∧
      StepsF (fetchW (loadImg s.mem base ws) base p.code.length) 0 s p.code.length t
        (NamedScalar.cost p.body) ∧
      Post p.body s t :=
  ⟨(compile_iff _ _).mpr ⟨p, ok, rfl⟩, sysA_form ok.lowered ok.2.2 compiler s base⟩

open Backend.Rv64 (image elf RSteps fetchR GP_VA)

/-- Structural translation of every emitted row by the decoded native Sys
compiler, not a claim about executing the resulting application. -/
theorem compile_rv64 (ok : Admitted xs p) :
    compile xs = some p.code ∧
    ∃ img P k v, image seedCode = .ok img ∧ decodePayload (elf img).data.toList = some P ∧
      RSteps P 0 (initialTarget (sysA p.code)) 5554 v k ∧ fetchR P 5554 = some .ecall ∧
      let bytes := output (targetMemory GP_VA v)
      FaithfulTranslation p.code bytes ∧ Commit (targetMemory GP_VA v) (sysA p.code).length bytes :=
  ⟨(compile_iff _ _).mpr ⟨p, ok, rfl⟩, sysA_faithful ok.lowered ok.2.2⟩

/-! ## Observed controls

These ASCII examples were checked against `./form --kind form` as well as
the raw RV64 register assembler. These small kernel reductions pin the byte
fixtures, not a general equivalence to either executable.
-/

private def fixture (s : String) : Bytes := s.toList.map Char.toNat

example : (compile (fixture "registers vectors x\nvectors=x\nx=vectors")).map assemble =
    some [0,2,0,0, 1,0,1,2, 0,2,0,0, 1,1,0,2] := by rfl

example : (compile (fixture "registers x y\nx=18446744073709551615")).map assemble =
    some [0, 0, 18446744073709551615, 0] := by rfl

example : compile (fixture "registers x y\nx=18446744073709551616") = none := by rfl
example : compile (fixture "registers x y\nx=000000000000000000000") = none := by rfl
example : compile (fixture "registers x if\nx=1") = none := by rfl
example : compile (fixture "registers x x\nx=1") = none := by rfl
example : compile (fixture "registers x y\nx=y1") = none := by rfl
example : compile (fixture "registers x y\nx=1y") = none := by rfl

-- A boundary control: the raw assembler rejects this non-ASCII comment,
-- while the CLI strips the comment first and emits `li 0 1`.
example : compile (fixture "registers x y\nx=1#" ++ [255]) = none := by rfl

end FormLang.Stage2.NamedParse
