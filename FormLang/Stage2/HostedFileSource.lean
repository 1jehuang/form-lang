import FormLang.Stage2.NamedControlEq
import FormLang.Stage2.HostedFileCode
import FormLang.Stage2.LinuxExecSeed

/-! Identify the actual shipped file service in an accepted Linux seed. The
kernel only evaluates the fixed syntax and name resolution. Neither caller
data nor host responses take part in this check. -/
namespace FormLang.Stage2.HostedFile
open NamedControl

def source : LinuxSeed.Source :=
  ⟨20, "bootstrap/files.form", include_str "../../bootstrap/files.form", true⟩

def program : Program := ⟨names, B.entry⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 65536 in
theorem source_parse : parse source.raw = some program := by
  unfold LinuxSeed.Source.raw source
  dsimp only
  rw [String.toList_ofList]
  decide +kernel

theorem listed : source ∈ LinuxSeed.sources :=
  List.getElem_mem (l := LinuxSeed.sources) (n := 13) (by decide)

theorem verified_code {bs : Artifact.Bytes} (ok : LinuxSeed.verify bs = true) :
    Admitted source.raw program ∧ LinuxSeed.extract bs 20 = some program.code := by
  obtain ⟨code, get, made⟩ := LinuxExec.verified_code ok listed
  obtain ⟨p, admitted, eq⟩ : ∃ p, Admitted source.raw p ∧ code = p.code := made.2
  cases admitted.1.unique (parse_iff.mp source_parse)
  exact ⟨admitted, get.trans (congrArg some eq)⟩

end FormLang.Stage2.HostedFile
