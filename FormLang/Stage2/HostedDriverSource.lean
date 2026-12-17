import FormLang.Stage2.NamedControlEq
import FormLang.Stage2.HostedDriverCode
import FormLang.Stage2.LinuxExecSeed

/-! Bind the slot 22 command stream to `bootstrap/driver.form`. The source
parse is a closed check on the literal file. Admission and code extraction
use the production verifier on the supplied Linux image. -/
-- This listing describes the mounted cold-stage program, not the extended frontend.
namespace FormLang.Stage2.HostedDriver
open NamedControl

def source : LinuxSeed.Source :=
  ⟨22, "bootstrap/driver.form", include_str "../../bootstrap/core/driver.form", true⟩

def program : Program := ⟨names, B.entry⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem source_parse : parse source.raw = some program := by
  unfold LinuxSeed.Source.raw source
  dsimp only
  rw [String.toList_ofList]
  decide +kernel

theorem listed : source ∈ LinuxSeed.sources :=
  List.getElem_mem (l := LinuxSeed.sources) (n := 15) (by decide)

theorem verified_code {bs : Artifact.Bytes} (ok : LinuxSeed.verify bs = true) :
    Admitted source.raw program ∧ LinuxSeed.extract bs 22 = some program.code := by
  obtain ⟨code, get, made⟩ := LinuxExec.verified_code ok listed
  obtain ⟨p, admitted, eq⟩ : ∃ p, Admitted source.raw p ∧ code = p.code := made.2
  cases admitted.1.unique (parse_iff.mp source_parse)
  exact ⟨admitted, get.trans (congrArg some eq)⟩

end FormLang.Stage2.HostedDriver
