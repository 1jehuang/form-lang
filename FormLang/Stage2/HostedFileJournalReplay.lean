import FormLang.Stage2.HostedFileJournal

/-!
# Directory replay of the mode-3 journal

These are equations of the journal's operational interpretation, not
assumptions about a host filesystem. The device is independent of the
script. In particular a write leaves `f.contents`, not necessarily `bs`.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPort (Event)
open HostPath (Parts)
open HostFile (Directory)
open Install (Device)

variable {d : Directory} {a : Parts} {w : WriteReplies} {f : Device}
  {es pre : List Event} {bs : Bytes} {k : List Char}

private theorem lookup_ite {p : Prop} [Decidable p] {e : Directory} :
    (if p then d else e) k = if p then d k else e k := by
  split <;> rfl

private theorem fold_keeps {ms : List Mutation} (hs : k ≠ stage a w)
    (safe : ∀ p, .rename p 0 ∈ ms → k ≠ target a) :
    ms.foldl (update a w f) d k = d k := by
  induction ms generalizing d with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons,ih (fun p h => safe p (List.mem_cons_of_mem _ h))]
    cases m with
    | rename p rc =>
      by_cases zero : rc = 0
      · subst rc
        rw [update,ite_eq_left rfl,put,ite_eq_right (safe p (by simp)),put,ite_eq_right hs]
      · rw [update,ite_eq_right zero]
    | _ => simp [update,lookup_ite,put,hs]

/-- Every event list, including every prefix of any run, frames unrelated keys. -/
theorem replay_frame (ht : k ≠ target a) (hs : k ≠ stage a w) :
    replay d a w f es k = d k :=
  fold_keeps hs (fun _ _ => ht)

theorem replay_before (no : ¬ ∃ p, Mutation.rename p 0 ∈ es.filterMap packet) :
    replay d a w f es (target a) = d (target a) :=
  fold_keeps (distinct a w).symm (fun p h => (no ⟨p,h⟩).elim)

private theorem created_iff (o : OpenReplies) :
    Write.opened 3 o = true ↔ creating o = true ∧ o.create.rc ≤ 2147483647 := by
  simp only [Write.opened,creating,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]

private theorem fold_guard (b : Bool) (m : Mutation) :
    (if b then [m] else []).foldl (update a w f) d = if b then update a w f d m else d := by
  cases b <;> rfl

private theorem guarded {p q : Prop} [Decidable p] [Decidable q] {e : Directory} :
    (if p then if q then d else e else e) = if p ∧ q then d else e := by
  by_cases h : p <;> simp [h]

private theorem fold_script :
    (script bs w).foldl (update a w f) d =
      let s := stage a w
      let created := if Write.opened 3 w.opening then put d s (some []) else d
      let written := if Write.started 3 w.opening then put created s (some f.contents) else created
      let moved := if moving bs w = true ∧ w.commit.rename.rc = 0 then
        put (put written s none) (target a) (written s) else written
      if cleaning bs w = true ∧ w.clean.unlink.rc = 0 then put moved s none else moved := by
  simp only [script,List.foldl_append,fold_guard,update,guarded,← created_iff]

/-- Opening creates the empty stage even when initial fstat subsequently
fails. Either successful name operation removes it. -/
theorem replay_stage (h : es.filterMap packet = script bs w) :
    replay d a w f es (stage a w) =
      if Write.opened 3 w.opening then
        if (moving bs w = true ∧ w.commit.rename.rc = 0) ∨
           (cleaning bs w = true ∧ w.clean.unlink.rc = 0) then none
        else if Write.started 3 w.opening then some f.contents else some []
      else d (stage a w) := by
  rw [replay,h,fold_script]
  by_cases op : Write.opened 3 w.opening = true
  · by_cases mv : moving bs w = true ∧ w.commit.rename.rc = 0 <;>
      simp [lookup_ite,put,distinct,op,mv]
  · simp [cleaning,moving,Write.started,op]

theorem replay_target (h : es.filterMap packet = script bs w) :
    replay d a w f es (target a) =
      if moving bs w = true ∧ w.commit.rename.rc = 0 then some f.contents else d (target a) := by
  rw [replay,h,fold_script]
  by_cases mv : moving bs w = true ∧ w.commit.rename.rc = 0
  · have moved := mv.1
    simp only [moving,Bool.and_eq_true] at moved
    simp [mv,moved.1.1.1,lookup_ite,put,(distinct a w).symm]
  · simp [mv,lookup_ite,put,(distinct a w).symm]

theorem rename_mem_iff {p rc : Nat} (h : es.filterMap packet = script bs w) :
    Mutation.rename p rc ∈ es.filterMap packet ↔
      moving bs w = true ∧ p = w.opening.directory.rc ∧ rc = w.commit.rename.rc := by
  rw [h]
  simp [script]

theorem renamed_iff (h : es.filterMap packet = script bs w) :
    (∃ p, Mutation.rename p 0 ∈ es.filterMap packet) ↔
      moving bs w = true ∧ w.commit.rename.rc = 0 := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨move,_,zero⟩ := (rename_mem_iff h).mp hp
    exact ⟨move,zero.symm⟩
  · rintro ⟨move,zero⟩
    exact ⟨_,(rename_mem_iff h).mpr ⟨move,rfl,zero.symm⟩⟩

private theorem guard_sublist (b : Bool) (m : Mutation) :
    (if b then [m] else []).Sublist [m] := by
  cases b <;> simp

theorem script_nodup (bs : Bytes) (w : WriteReplies) : (script bs w).Nodup := by
  unfold script
  refine List.Nodup.sublist
    ((((guard_sublist ..).append (guard_sublist ..)).append (guard_sublist ..)).append
      (guard_sublist ..)) ?_
  simp

/-- A cut in the original event stream may occur anywhere, including
between packets not selected for the journal. Once a rename has succeeded
there cannot be another in the suffix. -/
theorem replay_prefix (h : es.filterMap packet = script bs w) (hp : List.IsPrefix pre es) :
    ((¬ ∃ p, Mutation.rename p 0 ∈ pre.filterMap packet) →
      replay d a w f pre (target a) = d (target a)) ∧
    ((∃ p, Mutation.rename p 0 ∈ pre.filterMap packet) →
      replay d a w f es (target a) = replay d a w f pre (target a)) := by
  refine ⟨replay_before,?_⟩
  obtain ⟨tail,rfl⟩ := hp
  rintro ⟨p,past⟩
  have unique : (pre.filterMap packet ++ tail.filterMap packet).Nodup := by
    rw [← List.filterMap_append,h]
    exact script_nodup bs w
  have parent (q : Nat) (mem : Mutation.rename q 0 ∈ pre.filterMap packet ++ tail.filterMap packet) :
      q = w.opening.directory.rc := by
    rw [← List.filterMap_append] at mem
    exact ((rename_mem_iff h).mp mem).2.1
  have no : ¬ ∃ q, Mutation.rename q 0 ∈ tail.filterMap packet := by
    rintro ⟨q,future⟩
    have left := parent p (List.mem_append.mpr (.inl past))
    have right := parent q (List.mem_append.mpr (.inr future))
    exact (List.nodup_append.mp unique).2.2 _ past _ future (by rw [left,right])
  simp only [replay,List.filterMap_append,List.foldl_append]
  exact replay_before no

end FormLang.Stage2.HostedFile.Journal
