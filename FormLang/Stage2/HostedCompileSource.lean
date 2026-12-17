import FormLang.Stage2.NamedControlEq
import FormLang.Stage2.HostedCompileCode
import FormLang.Stage2.LinuxExecSeed

/-! Bind the complete slot 23 listing to the shipped `bootstrap/compile.form`.
The kernel parses this one fixed source. Actual admission and instruction
extraction follow from the independent production check of the image bytes. -/
-- This listing describes the mounted cold-stage program, not the extended frontend.
namespace FormLang.Stage2.HostedCompile
open NamedControl

def source : LinuxSeed.Source :=
  ⟨23, "bootstrap/compile.form", include_str "../../bootstrap/core/compile.form", true⟩

def program : Program := ⟨names, B.entry⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem source_parse : parse source.raw = some program := by
  unfold LinuxSeed.Source.raw source
  dsimp only
  rw [String.toList_ofList]
  decide +kernel

theorem listed : source ∈ LinuxSeed.sources :=
  List.getElem_mem (l := LinuxSeed.sources) (n := 16) (by decide)

theorem verified_code {bs : Artifact.Bytes} (ok : LinuxSeed.verify bs = true) :
    Admitted source.raw program ∧ LinuxSeed.extract bs 23 = some program.code := by
  obtain ⟨code,get,made⟩ := LinuxExec.verified_code ok listed
  obtain ⟨p,admitted,eq⟩ : ∃ p, Admitted source.raw p ∧ code = p.code := made.2
  cases admitted.1.unique (parse_iff.mp source_parse)
  exact ⟨admitted, get.trans (congrArg some eq)⟩

end FormLang.Stage2.HostedCompile
