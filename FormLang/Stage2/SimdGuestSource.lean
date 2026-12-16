import FormLang.Stage2.NamedControlEq
import FormLang.Stage2.SimdGuestCode
import FormLang.Stage2.LinuxExecSeed

/-!
# Slot 37 in the verified Linux seed

The only computation here is the kernel check of the fixed SIMD source
against its resolved statements. Admission (including widths, labels and
limits) follows from production verification, not a second pinned binary.
-/
namespace FormLang.Stage2.SimdGuest
open NamedControl

def source : LinuxSeed.Source :=
  ⟨37, "bootstrap/simd.form", include_str "../../bootstrap/simd.form", true⟩

def program : Program := ⟨names, B.entry⟩

-- Resolve *all* names and branch targets against the shipped file. No
-- dynamic path or guest input is evaluated by the kernel here.
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65536 in
theorem source_parse : parse source.raw = some program := by
  unfold LinuxSeed.Source.raw source
  dsimp only
  rw [String.toList_ofList]
  decide +kernel

theorem listed : source ∈ LinuxSeed.sources :=
  List.getElem_mem (l := LinuxSeed.sources) (n := 30) (by decide)

variable {bs : Artifact.Bytes}

theorem verified_code (ok : LinuxSeed.verify bs = true) :
    Admitted source.raw program ∧ LinuxSeed.extract bs 37 = some program.code := by
  obtain ⟨code,get,made⟩ := LinuxExec.verified_code ok listed
  obtain ⟨p,admitted,eq⟩ : ∃ p, Admitted source.raw p ∧ code = p.code := made.2
  cases admitted.1.unique (parse_iff.mp source_parse)
  exact ⟨admitted, get.trans (congrArg some eq)⟩

end FormLang.Stage2.SimdGuest
