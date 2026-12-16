import FormLang.Sys.KResidentReviewList

namespace FormLang.Sys.KResident.Review
open KServiceSession (Frame)

theorem apply_absent {m fs xs n bit i} (ok : apply? m fs xs = some (n, bit))
    (no : i ∉ fs.map Frame.owner) : view n i = view m i := by
  induction fs generalizing m xs bit with
  | nil =>
    cases xs <;> simp [apply?] at ok
    rw [ok.1]
  | cons f fs ih =>
    obtain ⟨u, ys, _, _, rfl, _, tl, _⟩ := apply_split ok
    simp only [List.map_cons, List.mem_cons, not_or] at no
    exact (ih tl no.2).trans (view_other no.1 m u)

theorem apply_at {m fs xs n f} (ok : apply? m fs xs = some (n, true))
    (unique : (fs.map Frame.owner).Nodup) (mem : f ∈ fs) :
    (f.owner, view n f.owner) ∈ xs ∧
      debit? (view m f.owner) f (view n f.owner) = some true := by
  induction fs generalizing m xs with
  | nil => contradiction
  | cons g fs ih =>
    obtain ⟨u, ys, head, tail, rfl, hd, tl, bits⟩ := apply_split ok
    obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp bits.symm
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | later
    · rw [apply_absent tl unique.1, view_self]
      exact ⟨List.mem_cons_self, hd⟩
    · obtain ⟨readback, debit⟩ := ih tl unique.2 later
      have ne : f.owner ≠ g.owner := fun eq =>
        unique.1 (List.mem_map.mpr ⟨f, later, eq⟩)
      rw [view_other ne] at debit
      exact ⟨List.mem_cons_of_mem _ readback, debit⟩

end FormLang.Sys.KResident.Review
