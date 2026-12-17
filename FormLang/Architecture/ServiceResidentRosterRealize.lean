import FormLang.Architecture.ServiceResidentRosterCuts
import FormLang.Architecture.ServiceResidentRosterGate

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)
open ServiceResidentWitnessElf

theorem realize {a z log} (ok : run a log = some z) : ∃ rows, Shared Full log rows := by
  induction log generalizing a with
  | nil => exact ⟨[], .nil⟩
  | cons e log ih =>
    cases hs : step a e with
    | none => simp [run, List.foldlM_cons, hs] at ok
    | some d =>
      obtain ⟨rows, rest⟩ := ih (a := d) (by simpa [run, List.foldlM_cons, hs] using ok)
      cases e with
      | gap p g => exact ⟨[] :: rows, .cons (.gap p g) rest⟩
      | boot b =>
        obtain ⟨h,m,n,u,c⟩ := apply_iff.mp (show b.apply? a = some d from hs)
        obtain ⟨bs,t,v⟩ := Grant.verify c.start c.paid
        have forecast := v.forecast
        rw [← (start_iff.mp c.start).2.1] at forecast
        refine ⟨t.entries :: rows, .cons (.boot forecast ?_) rest⟩
        cases bs with
        | cons first tail => exact .inr (Custody.complete c.start v)
        | nil =>
          refine .inl ⟨by simpa [Boot.visit] using v.order, ?_, ?_⟩
          · suffices ∀ {i o es}, Sys.KResident.Session i o h [] es u → es = [] from this v.run
            intro i o es s
            cases s with
            | run _ trace => cases trace; rfl
          intro ram cpu plan ie tail irq
          obtain ⟨x,boot⟩ := Startup.boot ram cpu plan
          obtain ⟨q,r,replies,proof⟩ := (Custody.empty (b := b.visit 0) v boot ie tail irq).2.2
          exact ⟨x,q,r,replies,boot,proof⟩

#print axioms realize
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
