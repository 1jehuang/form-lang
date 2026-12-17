import FormLang.Stage2.NamedControlEq
import FormLang.Stage2.TermParserGuestCode
import FormLang.Stage2.LinuxExecSeed

/-!
# Slot 10 in the verified Linux seed

The only computation here is the kernel check of the fixed 14 KiB source
against its resolved statements. Admission (including widths, labels and
limits) follows from cold-stage verification, not a second pinned binary.
-/
-- This listing describes the mounted cold-stage program, not the extended frontend.
namespace FormLang.Stage2.TermParserGuest
open NamedControl

def source : LinuxSeed.Source :=
  ⟨10, "bootstrap/parse.form", include_str "../../bootstrap/core/parse.form", true⟩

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
  List.getElem_mem (l := LinuxSeed.sources) (n := 3) (by decide)

variable {bs : Artifact.Bytes}

theorem verified_code (ok : LinuxSeed.verify bs = true) :
    Admitted source.raw program ∧ LinuxSeed.extract bs 10 = some program.code := by
  obtain ⟨code,get,made⟩ := LinuxExec.verified_code ok listed
  obtain ⟨p,admitted,eq⟩ : ∃ p, Admitted source.raw p ∧ code = p.code := made.2
  cases admitted.1.unique (parse_iff.mp source_parse)
  exact ⟨admitted, get.trans (congrArg some eq)⟩

theorem verified_guest (ok : LinuxSeed.verify bs = true) :
    Valid B.entry ∧ ∃ start, LinuxExec.Guest bs 10 start program.code :=
  ⟨(verified_code ok).1.valid, LinuxExec.verified_guest ok (verified_code ok).2 (by decide)⟩

end FormLang.Stage2.TermParserGuest
