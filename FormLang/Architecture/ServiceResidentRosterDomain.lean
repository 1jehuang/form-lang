import FormLang.Architecture.ServiceResidentRosterJoint

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

theorem distinct (log : List Event) : (principals log).Nodup := by
  suffices h : ∀ xs : List Nat, xs.eraseDups.Nodup from h _
  intro xs
  induction xs using (measure List.length).wf.induction with
  | h xs ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.eraseDups_cons, List.nodup_cons]
      exact ⟨by simp [List.mem_eraseDups], ih _ (Nat.lt_succ_of_le (List.length_filter_le ..))⟩

theorem listed {a z log} (ok : run a log = some z) {p} (mem : p ∈ principals log) :
    ∃ x y, a p = some x ∧ z p = some y := by
  induction log generalizing a with
  | nil => simp [principals] at mem
  | cons e log ih =>
    obtain ⟨t,one,more⟩ := Option.bind_eq_some_iff.mp ok
    simp only [principals,List.mem_eraseDups,List.flatMap_cons,List.mem_append] at mem
    have start : ∃ x, a p = some x := by
      rcases mem with here | later
      · cases e with
        | boot b =>
          obtain ⟨_,_,_,_,c⟩ := apply_iff.mp one
          obtain ⟨⟨i,q⟩,seat,rfl⟩ := List.mem_map.mp here
          obtain ⟨x,hx,_⟩ := c.present i q seat
          exact ⟨x,hx⟩
        | gap q g =>
          simp [participants] at here
          subst q
          obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp one
          exact ⟨x,hx⟩
      · obtain ⟨x,_,hx,_⟩ := ih more (List.mem_eraseDups.mpr later)
        rcases project_step one p with ⟨_,same⟩ | ⟨_,w,_,_,hw,_⟩
        · exact ⟨x,same.symm.trans hx⟩
        · exact ⟨w,hw⟩
    obtain ⟨x,hx⟩ := start
    obtain ⟨y,hy,_⟩ := (projection ok p).2 x hx
    exact ⟨x,y,hx,hy⟩

theorem untouched {a z log} (ok : run a log = some z) {p} (off : p ∉ principals log) :
    z p = a p ∧ parts p log = [] := by
  induction log generalizing a with
  | nil => cases Option.some.inj ok; exact ⟨rfl,rfl⟩
  | cons e log ih =>
    obtain ⟨t,one,more⟩ := Option.bind_eq_some_iff.mp ok
    simp only [principals,List.mem_eraseDups,List.flatMap_cons,List.mem_append,not_or] at off
    obtain ⟨eq,empty⟩ := ih more (fun h => off.2 (List.mem_eraseDups.mp h))
    have skip : pick p e = none := by
      cases e with
      | boot b =>
        obtain ⟨_,_,_,_,c⟩ := apply_iff.mp one
        cases idx : b.index p with
        | none => simp [pick,idx]
        | some i => exact False.elim (off.1 (List.mem_map.mpr ⟨(i,p),c.index_iff.mp idx,rfl⟩))
      | gap q g =>
        have ne : p ≠ q := by simpa [participants] using off.1
        simp [pick,ne]
    rcases project_step one p with ⟨_,same⟩ | ⟨_,_,_,hit,_⟩
    · exact ⟨eq.trans same,by simpa [parts,skip] using empty⟩
    · simp [skip] at hit

#print axioms distinct
#print axioms listed
#print axioms untouched
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
