import FormLang.Sys.KResidentProof

namespace FormLang.Sys.KResident
open KService KServiceSession

private theorem other_owner {s f r t i} (step : Step s f r t) (ne : i ≠ f.owner) :
    t i = s i := by
  cases step with
  | malformed => rfl
  | decoded ok _ => simp [KTrace.update, (Frame.bounds ok).1, ne]

private theorem History.absent {n s es m u i} (tr : History n s es m u)
    (miss : i ∉ es.map (fun e => e.frame.owner)) : u i = s i := by
  induction tr with
  | nil => rfl
  | cons step _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at miss
    exact (ih miss.2).trans (other_owner step miss.1)

private theorem History.single_account {n s es m u} {e : Entry} {q : Request}
    (tr : History n s es m u) (unique : (es.map fun x => x.frame.owner).Nodup)
    (mem : e ∈ es) (dec : e.frame.decode = some q) :
    (e.response, e.post) = dispatch KInvoke.engine (s q.owner) q ∧ u q.owner = e.post := by
  induction tr with
  | nil => cases mem
  | @cons n s f r t es m u step tail ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | later
    · change f.decode = some q at dec
      constructor
      · change (r, t f.owner) = _
        cases step with
        | malformed bad => simp [bad] at dec
        | decoded ok call =>
          obtain rfl := Option.some.inj (ok.symm.trans dec)
          simp [KTrace.update, call.refines, (Frame.bounds ok).1]
      · rw [(Frame.bounds dec).1]
        exact tail.absent unique.1
    · have ne : q.owner ≠ f.owner := by
        intro eq
        exact unique.1 (List.mem_map.mpr ⟨e, later, (Frame.bounds dec).1.symm.trans eq⟩)
      rw [← other_owner step ne]
      exact ih unique.2 later

/-- Each decoded entry uses its owner's intake account and leaves that owner's final balance. -/
theorem Batch.Valid.account {h : Header} {s : State} {b : Batch} {e : Entry} {q : KService.Request}
    (ok : Batch.Valid h s b) (mem : e ∈ (play s b).entries) (dec : e.frame.decode = some q) :
    (e.response, e.post) = KService.dispatch KInvoke.engine (bank s.accounts q.owner) q ∧
    bank (play s b).after.accounts q.owner = e.post := by
  apply (play_history s b).single_account _ mem dec
  have perm := ok.permutation.map Frame.owner
  rw [List.map_map, Batch.submitted, List.map_map] at perm
  apply perm.nodup_iff.mpr
  change (b.packets.map Prod.fst).Nodup
  rw [ok.ids]
  exact List.filter_sublist.nodup List.nodup_range

end FormLang.Sys.KResident
