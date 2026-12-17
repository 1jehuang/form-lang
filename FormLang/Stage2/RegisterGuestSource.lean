import FormLang.Stage2.NamedControlEq
import FormLang.Stage2.RegisterGuestCode
import FormLang.Stage2.LinuxExecSeed

/-!
# Slot 8 is the checked named assembler

The kernel compares the fixed named source to its complete resolved body.
Admission, the compiled payload and its agreement with the independent Sys A
seed come from production verification of the supplied ELF, not a second
assembler implementation or an assumed successful guest execution.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedControl

def source : LinuxSeed.Source :=
  ⟨8, "bootstrap/registers.form", include_str "../../bootstrap/registers.form", true⟩

def program : Program := ⟨names, B.entry⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem source_parse : parse source.raw = some program := by
  unfold LinuxSeed.Source.raw source
  dsimp only
  rw [String.toList_ofList]
  decide +kernel

theorem listed : source ∈ LinuxSeed.sources :=
  List.getElem_mem (l := LinuxSeed.sources) (n := 1) (by decide)

variable {bs : Artifact.Bytes}

theorem verified_code (ok : LinuxSeed.verify bs = true) :
    Admitted source.raw program ∧ LinuxSeed.extract bs 8 = some program.code := by
  obtain ⟨code,get,made⟩ := LinuxExec.verified_code ok listed
  obtain ⟨p,admitted,eq⟩ : ∃ p, Admitted source.raw p ∧ code = p.code := made.2
  cases admitted.1.unique (parse_iff.mp source_parse)
  exact ⟨admitted,get.trans (congrArg some eq)⟩

/-- `LinuxSeed.registerSeed` includes `bootstrap/registers-seed.form`.
Its parsed rows coincide with the code of the very same resolved body. -/
theorem verified_seed (ok : LinuxSeed.verify bs = true) :
    Front.parseString LinuxSeed.registerSeed = some (.asm program.code) := by
  obtain ⟨code,parsed,get⟩ := (LinuxSeed.verified_programs ok).2.2
  have eq : code = program.code := Option.some.inj (get.symm.trans (verified_code ok).2)
  exact eq ▸ parsed

end FormLang.Stage2.RegisterGuest
