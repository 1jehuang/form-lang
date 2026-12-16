import FormLang.Architecture.ServiceResidentAdmission
import FormLang.Architecture.ServiceResidentScrubPath
import FormLang.Architecture.ServiceResidentScrubGuest
import FormLang.Architecture.ServiceResidentScrubReset

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open ServiceResidentWitnessElf

/-- The resident admission projection preserves both cleanup text ranges. -/
theorem admitted {mem x i device d r y k}
    (path : ServiceResidentWitnessElf.Admission.Run mem x i device d r y k)
    (hi : i < 16) (a : Nat) (loc : a < 0x101000 ∨ (0x11e000 ≤ a ∧ a < 0x11f000)) :
    y.m.mem a = x.m.mem a := by
  refine Eq.trans ?_ (Admission.frame x hi a (by omega))
  cases path with
  | reject | cancel => rfl
  | invoke hand e result =>
    rcases loc with lo | ⟨bot, top⟩
    · obtain ⟨_,_,cl,_,_,p,_,_,ep,done⟩ := e.run
      have stack := result.post.stack.lo
      rw [ServicePilotRestoreRaw.off _ _ (by unfold ServicePilotKeptMasked.Masked; omega),
        result.post.frame _ (by unfold ServiceResidentReset.Written; omega),
        e.fills.off _ (by
          intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega),
        at_low resident_checks e.start.context ep done a lo, path_low cl p a lo,
        e.ref.entry, guest_low e.start a lo, hand.below a (by omega)]
    · exact result.frame a (by omega) (by omega)

#print axioms admitted
end FormLang.Architecture.ServiceResidentWipe.Scrub
