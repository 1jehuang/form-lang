import FormLang.Stage2.ImportsGuestDfsLookup

/-! Enqueue exactly one missing name, including its NUL. The temporary
queue lives above all possible normalized output and below the immutable
snapshot. The state-2 mark prevents a second request of the same name. -/
namespace FormLang.Stage2.ImportsGuest.Dfs
open ProofJobs ProofImports SelfHost SelfHost.Stage1 Trie

structure Enqueued (s t : St) (key : Cells) : Prop where
  cursor : t.regs R.requests = s.regs R.requests + key.length + 1
  regs : ∀ r, r ≠ R.start → r ≠ R.requests → t.regs r = s.regs r
  data : At t.mem (s.regs R.requests) (key ++ [0])
  same : ∀ i, i < s.regs R.requests ∨ t.regs R.requests ≤ i → t.mem i = s.mem i

variable {files : List File} {stack : Stack} {st : State} {name key rest : Cells}
  {d : Dict} {s t : St} {missing : List Cells}

private theorem copyName (ne : key ≠ []) (data : At s.mem (s.regs R.start) key)
    (stop : s.regs R.stop = s.regs R.start + key.length)
    (apart : s.regs R.requests + key.length ≤ s.regs R.start) :
    ∃ t, Run B.request s B.resume t ∧ Enqueued s t key := by
  obtain ⟨u,run,b⟩ := Copy.run (l := .request) (i := R.start) (j := R.requests) (k := R.stop)
    (q := B.request.drop 4) rfl (by decide) (by decide) (by decide) ne data stop apart
  let t := setReg (store u (u.regs R.requests) 0) R.requests (u.regs R.requests + 1)
  have last : Run (B.request.drop 4) u B.resume t :=
    Run.store (Run.assign (Run.jump (l := .resume) Run.refl))
  refine ⟨t,run.trans last,congrArg (· + 1) b.out,?_,?_,?_⟩
  · intro r x y
    exact (ite_eq_right y).trans (b.regs r x y)
  · change At (Isa.upd u.mem (u.regs R.requests) 0) _ _
    rw [b.out]; exact At_snoc b.data 0
  · intro i away
    change i < s.regs R.requests ∨ u.regs R.requests + 1 ≤ i at away
    have := b.out
    exact (ite_eq_right (show i ≠ u.regs R.requests by omega)).trans (b.same _ (by omega))

private theorem Queue.push (q : Queue s missing) (b : Enqueued s t key)
    (bound : t.regs R.requests ≤ 2636432) : Queue t (key :: missing) := by
  refine ⟨?_,?_,bound⟩
  · rw [asked_cons,At_append,←q.cursor]
    exact ⟨At_frame q.data (fun _ _ hi => b.same _ (.inl (q.cursor.symm ▸ hi))),b.data⟩
  · rw [b.cursor,q.cursor,asked_cons,List.length_append,List.length_append,List.length_singleton]; omega

private theorem request_stamp (outside : key ∉ path name stack) :
    stamps (path name stack) {st with missing := key :: st.missing} =
      fun x => if x = key then 2 else stamps (path name stack) st x := by
  funext x
  by_cases hit : x = key
  · subst x; simp [stamps,outside]
  · simp [stamps,hit]

/-- The length consumed from the import line pays for all request bytes
and the terminator, even if a subsequent visit will reject the source. -/
theorem Lookup.enqueue (a : Lookup files name stack st key rest d s) (outside : key ∉ path name stack) :
    ∃ t, Run B.missing s B.next_line t ∧
      Scan files name stack {st with missing := key :: st.missing} rest d t := by
  let u := store s (d key + 4) 2
  let after := {st with missing := key :: st.missing}
  have first : Run B.missing s B.request u := by
    unfold u; rw [←a.cursor]; exact Run.store (Run.label Run.refl)
  have bank : Bank files (path name stack) after d u := a.toBank.paint a.found (request_stamp outside)
  have loc := a.db.trie.bounds _ a.found
  have same (i : Nat) (lt : i < 4800000) : u.mem i = s.mem i := ite_eq_right (by omega)
  have keyData : At u.mem (u.regs R.start) key := by
    change At u.mem (s.regs R.start) key
    have high := a.span
    have := a.stop
    exact At_frame a.data fun i lo hi => same _ (by omega)
  have ne : key ≠ [] := by
    intro eq
    have valid := a.keyValid
    rw [eq] at valid; contradiction
  have avail := a.request
  have low := a.start
  obtain ⟨t,copy,b⟩ := copyName ne keyData a.stop
    (show s.regs R.requests + key.length ≤ s.regs R.start by omega)
  have advanced : t.regs R.requests = s.regs R.requests + key.length + 1 := b.cursor
  have bound : t.regs R.requests ≤ 2636432 := by unfold fuel at avail; omega
  have left : 1850000 ≤ u.regs R.requests := by
    change 1850000 ≤ s.regs R.requests; rw [a.queue.cursor]; omega
  have q : Queue u st.missing := a.queue.frame rfl (fun _ _ _ => same _ (by have := a.queue.bound; omega))
  have hi (i : Nat) (lo : 2700000 ≤ i) : t.mem i = u.mem i := b.same _ (.inr (by omega))
  have below (i : Nat) (lo : i < 1850000) : t.mem i = s.mem i :=
    (b.same _ (.inl (by omega))).trans (same _ (by omega))
  have top := a.top
  have bounds := a.bounds
  have text (i : Nat) (lo : 2700000 ≤ i) (lt : i < 4797152) : t.mem i = s.mem i :=
    (hi i lo).trans (same _ (by omega))
  have next := bank.frame (t := t) (b.regs _ (by decide) (by decide))
    (b.regs _ (by decide) (by decide)) (b.regs _ (by decide) (by decide))
    (b.same _ (.inl (by omega))) (b.same _ (.inl (by omega))) hi
  have active : Active files name stack after d t := by
    refine ⟨next,q.push b bound,a.depth,(b.regs _ (by decide) (by decide)).trans top,
      a.saved.frame (.refl _) (fun _ _ _ => below _ (by omega)) text,a.live,?_⟩
    rw [below _ (by omega),a.node]
  have cursor : t.regs R.out = s.regs R.out := b.regs _ (by decide) (by decide)
  have heap : t.regs R.heap = s.regs R.heap := b.regs _ (by decide) (by decide)
  have ready : Resume files name stack after rest d t := by
    have out := a.room.out
    refine ⟨active,a.bytes,?_,a.out.frame cursor (fun _ _ _ => below _ (by omega)),
      by rw [cursor]; exact out,?_,by rw [heap]; exact a.room.heap⟩
    · rw [below _ (by omega)]; exact a.text.frame text
    · rw [advanced]; exact avail
  obtain ⟨v,last,scan⟩ := ready.run
  exact ⟨v,first.trans (copy.trans last),scan⟩

end FormLang.Stage2.ImportsGuest.Dfs
