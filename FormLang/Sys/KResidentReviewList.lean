import FormLang.Sys.KResidentReviewDebit
import FormLang.Sys.KResidentReviewBook

namespace FormLang.Sys.KResident.Review
open KServiceSession (Frame)

/-- Only `some (_, true)` grants the batch. A valid raw refusal yields diagnostic false. -/
def apply? (m : Book) : List Frame → Book → Option (Book × Bool)
  | [], [] => some (m, true)
  | f :: fs, (i, u) :: xs =>
    if i = f.owner then
      match debit? (view m i) f u with
      | none => none
      | some head =>
        match apply? (write m i u) fs xs with
        | none => none
        | some (n, tail) => some (n, head && tail)
    else none
  | _, _ => none

theorem apply_split {m fs xs n bit f} (ok : apply? m (f :: fs) xs = some (n, bit)) :
    ∃ u ys head tail, xs = (f.owner, u) :: ys ∧
      debit? (view m f.owner) f u = some head ∧
      apply? (write m f.owner u) fs ys = some (n, tail) ∧ bit = (head && tail) := by
  rcases xs with _ | ⟨⟨i, u⟩, ys⟩
  · simp [apply?] at ok
  rw [apply?] at ok
  split at ok <;> try contradiction
  subst i
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
  exact ⟨u, ys, _, _, rfl, by assumption, by assumption, rfl⟩

theorem apply_cons {m n f fs i u xs} :
    apply? m (f :: fs) ((i, u) :: xs) = some (n, true) ↔
      i = f.owner ∧ debit? (view m i) f u = some true ∧
      apply? (write m i u) fs xs = some (n, true) := by
  constructor
  · intro ok
    obtain ⟨v, ys, head, tail, eq, hd, tl, bits⟩ := apply_split ok
    simp only [List.cons.injEq, Prod.mk.injEq] at eq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
    obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp bits.symm
    exact ⟨rfl, hd, tl⟩
  · rintro ⟨rfl, hd, tl⟩
    simp [apply?, hd, tl]

theorem apply_ids {m fs xs n bit} (ok : apply? m fs xs = some (n, bit)) :
    xs.map Prod.fst = fs.map Frame.owner := by
  induction fs generalizing m xs bit with
  | nil => cases xs <;> simp_all [apply?]
  | cons f fs ih =>
    obtain ⟨u, ys, _, _, rfl, _, tl, _⟩ := apply_split ok
    simp only [List.map_cons, ih tl]

theorem apply_small {m fs xs n bit} (ok : apply? m fs xs = some (n, bit))
    (a : Small m) (b : ∀ p ∈ xs, p.1 < 16) : Small n := by
  induction fs generalizing m xs bit with
  | nil =>
    cases xs <;> simp [apply?] at ok
    exact ok.1 ▸ a
  | cons f fs ih =>
    obtain ⟨u, ys, _, _, rfl, _, tl, _⟩ := apply_split ok
    exact ih tl (a.write (b _ List.mem_cons_self) u) (fun p hp => b p (List.mem_cons_of_mem _ hp))

end FormLang.Sys.KResident.Review
