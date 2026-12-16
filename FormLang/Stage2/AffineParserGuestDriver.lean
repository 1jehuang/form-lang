import FormLang.Stage2.AffineParserGuest
import FormLang.Stage2.ProofDriverAffine

/-! Discharge the proof driver's slot 14 contract with the installed
parser. `AffineCalls` supplies invocation, staging and return observations
for reached affine jobs, not a successful result or matching frame. -/
namespace FormLang.Stage2.AffineParserGuest
open ProofDriver

/-- No parser-correctness assumption remains in the driver corollaries. -/
theorem driver_return : AffineReturn := @verified_return

variable {bs : Artifact.Bytes} {h : RAM} {io : Ports} {j : ProofJobs.Job} {p : ProofSource.Plan}

/-- A reached affine job either reports failure or passes the actual
caller frame checks with the exact source frame. The equivalence concerns
slot 15 on that same frame, not a second freely chosen proof record. -/
theorem driver_frame (calls : AffineCalls bs h io) (verified : LinuxSeed.verify bs = true)
    (bound : header h = true) (valid : j.valid (large (h 12012)) = true)
    (hit : j ∈ (ProofDriver.run h io).seen) (kind : j.kind = 5) :
    parsed h io j 524287 = 0 ∨ ∃ f, AffineSource.parse j.text (snapshot h).image = some f ∧
      frame h io j = f.words ∧ precheck h io j = 0 ∧
      (LinuxExec.Observed bs 15 (frame h io j) 1 ↔
        ∀ x, AffineCheck.run f.code x f.out = AffineCheck.rhs f.terms x) := by
  rcases calls.publication verified driver_return bound valid hit kind with bad | ⟨guard,matchFrame⟩
  · exact .inl bad
  obtain ⟨f,source,same⟩ := affine_match_iff.mp matchFrame
  refine .inr ⟨f,(AffineSource.parse_iff ..).mpr source,same.symm,guard,?_⟩
  rw [← same]
  exact LinuxExec.verified_affine_observed_iff verified source

/-- The independent affine preflight is now a consequence of the reached
machine calls. Logic and term preflight are separate obligations. -/
theorem driver_corresponds (calls : AffineCalls bs h io) (verified : LinuxSeed.verify bs = true)
    (ok : verdict h io = 1)
    (logic : ProofLogic.preflight p.assigned (frames h io 4) = true)
    (terms : ProofTerms.preflight (large (h 12012)) (snapshot h) (ProofTerms.lines p)
      (frames h io 3).head? = true) : Corresponds h io p :=
  calls.corresponds verified driver_return ok logic terms

end FormLang.Stage2.AffineParserGuest
