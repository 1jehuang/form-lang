import FormLang.Stage2.LogicParserGuestRun
import FormLang.Stage2.LinuxExecSeed

/-!
# Slot 12 in the verified Linux seed

The only computation here is the kernel check of the fixed source
against its resolved statements. Admission (including widths, labels and
limits) follows from production verification, not a second pinned binary.
-/
namespace FormLang.Stage2.LogicParserGuest
open NamedControl NamedScalar

def source : LinuxSeed.Source :=
  ⟨12, "bootstrap/logic_source.form", include_str "../../bootstrap/logic_source.form", true⟩

def program : Program := ⟨names, B.entry⟩

section
deriving instance DecidableEq for Op, Expr, Line, Test, Cmd, Program

-- Resolve *all* names and branch targets against the shipped file. No
-- dynamic path or guest input is evaluated by the kernel here.
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65536 in
theorem source_parse : parse source.raw = some program := by
  unfold LinuxSeed.Source.raw source
  dsimp only
  rw [String.toList_ofList]
  decide +kernel

attribute [-instance] instDecidableEqOp instDecidableEqExpr instDecidableEqLine
  instDecidableEqTest instDecidableEqCmd instDecidableEqProgram
end

theorem listed : source ∈ LinuxSeed.sources :=
  List.getElem_mem (l := LinuxSeed.sources) (n := 5) (by decide)

variable {bs : Artifact.Bytes}

theorem verified_code (ok : LinuxSeed.verify bs = true) :
    Admitted source.raw program ∧ LinuxSeed.extract bs 12 = some program.code := by
  obtain ⟨code,get,made⟩ := LinuxExec.verified_code ok listed
  obtain ⟨p,admitted,eq⟩ : ∃ p, Admitted source.raw p ∧ code = p.code := made.2
  cases admitted.1.unique (parse_iff.mp source_parse)
  exact ⟨admitted, get.trans (congrArg some eq)⟩

theorem verified_guest (ok : LinuxSeed.verify bs = true) :
    Valid B.entry ∧ ∃ start, LinuxExec.Guest bs 12 start program.code :=
  ⟨(verified_code ok).1.valid, LinuxExec.verified_guest ok (verified_code ok).2 (by decide)⟩

open Isa

private theorem fetched_steps {code : List Instr} {m base i j s t c}
    (trace : StepsF (fetchW (loadImg m base (assemble code)) base code.length) i s j t c) :
    Steps code i s j t c := by
  induction trace with
  | refl => exact .refl
  | step hf hs _ ih => rw [fetchW_load] at hf; exact .step hf hs ih

/-- Recover the named trace at the *same cost* from an arbitrary complete
fetched execution of the extracted module. Separate instruction memory,
natural ISA semantics. No assumption about the parser's result frame. -/
theorem verified_path {code : List Instr} {m base s t c}
    (ok : LinuxSeed.verify bs = true) (get : LinuxSeed.extract bs 12 = some code)
    (trace : StepsF (fetchW (loadImg m base (assemble code)) base code.length)
      0 s code.length t c) : Path B.entry B.entry (view 23 s) [] (view 23 t) c := by
  obtain ⟨admitted,read⟩ := verified_code ok
  cases Option.some.inj (read.symm.trans get)
  have lowered : NamedControl.lower B.entry = some program.code := admitted.lowered
  exact lower_sound (n := 23) (p := B.entry) (code := program.code) lowered (fetched_steps trace)

theorem verified_success {code : List Instr} {m base s t c}
    (ok : LinuxSeed.verify bs = true) (get : LinuxSeed.extract bs 12 = some code)
    (trace : StepsF (fetchW (loadImg m base (assemble code)) base code.length)
      0 s code.length t c) (status : t.mem 524286 = 0) :
    Success B.entry (view 23 s) (view 23 t) :=
  ⟨⟨_,verified_path ok get trace⟩,status⟩

end FormLang.Stage2.LogicParserGuest
