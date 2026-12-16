import FormLang.Architecture.ServiceResidentEnrollSpill
import FormLang.Architecture.ServiceResidentScrubChain
import FormLang.Architecture.ServiceResidentBoundary

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentWipe

/-- The live spills preserve cleanup text and the loader's zero staging bytes. -/
theorem Active.protected {ram cpu plan x p c} (a : Active x p c)
    (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (i ax cx dx : Nat) (z f : Bool) :
    let y := machine (point (spill c) 0x11e428 i ax cx dx z f)
    Scrub.Text (ServicePilotLiveDecode.bytes y) ∧ Controller.CleanStage y := by
  intro y
  obtain ⟨u, cut⟩ := set.cuts 1419 (Nat.le_refl _)
  have eq : u = p := Option.some.inj (cut.taken.symm.trans set.actual)
  subst u
  have frame (k : Nat) (out : k < 0x101000 ∨ 0x11b900 ≤ k ∧ k < 0x11f000) :
      y.m.mem k = x.m.mem k :=
    (a.exterior k (by omega)).trans (cut.frame k (by unfold Prime.Allowed Scheduler.GP; omega))
  constructor
  · apply Scrub.Text.move (ServiceResident.Cleanup.initial boot)
    intro k site
    exact frame k (by unfold Scrub.Site at site; omega)
  · intro k lo hi
    have zero : y.m.mem (cell k) = 0 :=
      (frame _ (by unfold cell; omega)).trans ((boot.armed.high _ (by unfold cell; omega)).trans
        (ServiceResidentImage.bss resident_image ram _ 8 (by unfold cell; omega) (by unfold cell; omega)))
    rw [Scrub.Low.byte, zero]
    simp [Isa.getB]

#print axioms Active.protected
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
