import FormLang.Stage2.NamedControlEq
import FormLang.Stage2.HostedProofCode
import FormLang.Stage2.LinuxExecSeed

/-! Bind every branch and scalar expression to the checked Linux seed source.
Only the fixed source is evaluated here. Admission and instruction extraction
come from the independent production verification of the supplied bytes. -/
namespace FormLang.Stage2.HostedProof
open NamedControl

def source : LinuxSeed.Source :=
  ⟨21, "bootstrap/proofs.form", include_str "../../bootstrap/proofs.form", true⟩

def program : Program := ⟨names, B.entry⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
theorem source_parse : parse source.raw = some program := by
  unfold LinuxSeed.Source.raw source
  dsimp only
  rw [String.toList_ofList]
  decide +kernel

theorem listed : source ∈ LinuxSeed.sources :=
  List.getElem_mem (l := LinuxSeed.sources) (n := 14) (by decide)

theorem verified_code {bs : Artifact.Bytes} (ok : LinuxSeed.verify bs = true) :
    Admitted source.raw program ∧ LinuxSeed.extract bs 21 = some program.code := by
  obtain ⟨code,get,made⟩ := LinuxExec.verified_code ok listed
  obtain ⟨p,admitted,eq⟩ : ∃ p, Admitted source.raw p ∧ code = p.code := made.2
  cases admitted.1.unique (parse_iff.mp source_parse)
  exact ⟨admitted, get.trans (congrArg some eq)⟩

end FormLang.Stage2.HostedProof
