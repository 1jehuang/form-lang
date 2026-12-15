import FormLang.Sys.KResidentProof

namespace FormLang.Sys.KResident
open KServiceSession

private theorem History.position {n s es m u e} (tr : History n s es m u) (he : e ∈ es) :
    n < e.number ∧ e.number ≤ m := by
  have mem : e.number ∈ es.map Entry.number := List.mem_map_of_mem he
  rw [tr.numbers.2, List.mem_range'] at mem
  obtain ⟨i, lt, eq⟩ := mem
  rw [tr.numbers.1]
  omega

private theorem Batch.Valid.width {h s b} (ok : Batch.Valid h s b) :
    (play s b).after.count = s.count + b.packets.length := by
  have len := ok.permutation.length_eq
  simp only [Batch.submitted, List.length_map] at len
  rw [(play_history s b).numbers.1, len]

private theorem Dialogue.locate {h s input output bs es u pre b post}
    (d : Dialogue h s input output bs es u) (cut : bs = pre ++ b :: post) :
    ∃ t, Batch.Valid h t b ∧ t.count = s.count + (pre.flatMap Batch.submitted).length ∧
      ∀ a, a ∈ (play t b).entries ↔ a ∈ es ∧ t.count < a.number ∧ a.number ≤ (play t b).after.count := by
  induction d generalizing pre with
  | stop => cases pre <;> simp at cut
  | @turn s c _ _ _ _ _ ok more ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at cut
      obtain ⟨rfl, _⟩ := cut
      refine ⟨s, ok, rfl, fun a => ⟨fun ha => ⟨List.mem_append_left _ ha,
        (play_history s c).position ha⟩, ?_⟩⟩
      rintro ⟨ha, _, hi⟩
      exact (List.mem_append.mp ha).resolve_right fun r => (Nat.not_lt.mpr hi) (more.history.position r).1
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at cut
      obtain ⟨rfl, tail⟩ := cut
      obtain ⟨t, valid, count, loc⟩ := ih tail
      refine ⟨t, valid, ?_, fun a => ?_⟩
      · simp [count, ok.width, Batch.submitted, Nat.add_assoc]
      rw [loc, List.mem_append]
      constructor
      · exact fun ⟨ha, p⟩ => ⟨.inr ha, p⟩
      · rintro ⟨ha, lo, hi⟩
        refine ⟨ha.resolve_left fun l => ?_, lo, hi⟩
        have := (play_history s _).position l
        omega

private theorem owner_unique {xs : List Entry} (nd : (xs.map fun a => a.frame.owner).Nodup)
    {a e} (ha : a ∈ xs) (he : e ∈ xs) (eq : a.frame.owner = e.frame.owner) : a = e := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | left <;> rcases List.mem_cons.mp he with rfl | right
    · rfl
    · exact (fresh (List.mem_map.mpr ⟨e, right, eq.symm⟩)).elim
    · exact (fresh (List.mem_map.mpr ⟨a, left, eq⟩)).elim
    · exact ih rest left right

/-- The cut selects an occurrence even if identical packets recur in later rounds. -/
theorem Session.window {input output h bs es u pre b post} {f : Frame}
    (wire : Session input output h bs es u) (cut : bs = pre ++ b :: post) (offered : f ∈ b.submitted) :
    ∃ e ∈ es, e.frame = f ∧ (pre.flatMap Batch.submitted).length < e.number ∧
      e.number ≤ (pre.flatMap Batch.submitted).length + b.packets.length ∧ b.packets.length ≤ 16 ∧
      ∀ a ∈ es, (pre.flatMap Batch.submitted).length < a.number →
        a.number ≤ (pre.flatMap Batch.submitted).length + b.packets.length → a.frame.owner = f.owner → a = e := by
  cases wire with
  | run _ d =>
    obtain ⟨s, ok, start, loc⟩ := d.locate cut
    simp only [Header.start, Nat.zero_add] at start
    simp only [ok.width, start] at loc
    obtain ⟨e, mem, frame⟩ := List.mem_map.mp (ok.permutation.mem_iff.mpr offered)
    obtain ⟨he, lo, hi⟩ := (loc e).mp mem
    have sub : (b.packets.map Prod.fst).Sublist (List.range 16) := by
      rw [ok.ids]; exact List.filter_sublist
    refine ⟨e, he, frame, lo, hi, by simpa using sub.length_le, ?_⟩
    intro a ha l r owner
    apply owner_unique _ ((loc a).mpr ⟨ha,l,r⟩) mem (by rw [frame, owner])
    have nd := (ok.permutation.map Frame.owner).nodup_iff.mpr (by
      simpa [Batch.submitted, Function.comp_def] using sub.nodup List.nodup_range)
    simpa [Function.comp_def] using nd

/-- A full mask attains the bound even with empty packet bodies. -/
theorem Session.window_tight :
    ∃ input output h b es u, Session input output h [b] es u ∧ b.packets.length = 16 ∧
      ∃ e ∈ es, e.frame ∈ b.submitted ∧ e.number = 16 := by
  let h : Header := ⟨1, 65535, (owners 65535).map fun i => (i, ⟨0,0⟩)⟩
  let b : Batch := ⟨65535, (owners 65535).map fun i => (i, [])⟩
  have valid : Header.Valid h := by
    refine ⟨by decide, by decide, by decide, by decide, by simp [h, Function.comp_def], ?_⟩
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    simp [fits]
  have ok : Batch.Valid h h.start b := by
    refine ⟨by decide, by decide, by decide, by simp [b, Function.comp_def], ?_, by decide⟩
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    simp
  have wire := Session.run valid (.turn ok (.stop _))
  have width : b.packets.length = 16 := by decide
  have len := ok.permutation.length_eq
  simp only [Batch.submitted, List.length_map, width] at len
  have last : 16 ∈ ((play h.start b).entries ++ []).map Entry.number := by
    rw [wire.numbers.2.2, List.append_nil, len]
    decide
  obtain ⟨e, mem, num⟩ := List.mem_map.mp last
  refine ⟨_, _, _, _, _, _, wire, width, e, mem, ?_, num⟩
  rw [List.append_nil] at mem
  exact ok.permutation.mem_iff.mp (List.mem_map_of_mem mem)

end FormLang.Sys.KResident
