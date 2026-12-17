import FormLang.Architecture.ServiceResidentRosterJoint

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

private theorem dialogueOwners {h s i o bs es u} (trace : Dialogue h s i o bs es u) :
    ∀ e ∈ es, e.frame.owner ∈ Sys.KResident.owners h.enabled := by
  induction trace with
  | stop => simp
  | turn ok _ ih =>
    intro e mem
    rcases List.mem_append.mp mem with first | later
    · obtain ⟨lt,bit,_⟩ := ok.channel first
      exact List.mem_filter.mpr ⟨List.mem_range.mpr lt, bne_iff_ne.mpr
        (Sys.KReady.Progress.maskFlag_ne.mpr bit)⟩
    · exact ih e later

theorem Checked.offered {b a z h m n u es} (c : Checked b a z h m n u)
    (full : Full (.boot b) es) : ∀ e ∈ es, e.frame.owner ∈ Sys.KResident.owners h.enabled := by
  obtain ⟨_,_,verified⟩ := Grant.verify c.start c.paid
  cases full with
  | boot forecast _ =>
    rw [(start_iff.mp c.start).2.1, verified.forecast] at forecast
    cases forecast
    suffices ∀ {i o bs entries}, Sys.KResident.Session i o h bs entries u →
        ∀ e ∈ entries, e.frame.owner ∈ Sys.KResident.owners h.enabled from this verified.run
    intro i o bs entries session
    cases session with
    | run _ trace => exact dialogueOwners trace

#print axioms dialogueOwners
#print axioms Checked.offered
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
