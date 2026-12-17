import FormLang.Stage2.ProofFileEffects

/-!
# Descriptor-aware replay of the close script

These are properties of `Local.apply` under its single-stage contract.
The device contents are observations, not inferred from a write result.
Neither a successful close nor distinct parent and stage fd numbers are
required. A matching close consumes the modeled binding even on failure.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPath (Parts)
open HostFile (Directory)
open Install (Device)

variable {d : Directory} {f : Device} {a : Parts} {wr : WriteReplies} {bs : Bytes}
  {steps : List CloseStep} {fd n rc : Nat}

def omitClose : CloseStep → Option Mutation
  | .change m => some m
  | .close _ _ => none

theorem omitClose_script (bs : Bytes) (wr : WriteReplies) :
    (closeScript bs wr).filterMap omitClose = script bs wr := by
  have keep (ms : List Mutation) : (ms.map CloseStep.change).filterMap omitClose = ms := by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp [omitClose,ih]
  simp [closeScript,script_split,keep,apply_ite (List.filterMap omitClose),List.filterMap_cons,
    omitClose]

private theorem only_second {x y : CloseStep} {tail rest : List CloseStep}
    (eq : steps ++ x :: tail = y :: x :: rest) (ne : x ≠ y) (fresh : x ∉ rest) :
    steps = [y] := by
  cases steps with
  | nil => exact (ne (List.cons.inj eq).1).elim
  | cons _ steps =>
    obtain ⟨rfl,restEq⟩ := List.cons.inj eq
    cases steps with
    | nil => rfl
    | cons _ steps =>
      rw [← (List.cons.inj restEq).2] at fresh
      exact (fresh (List.mem_append_right _ List.mem_cons_self)).elim

/-- The whole prefix before a write is exactly the successful create. -/
theorem local_write_cut
    (hp : List.IsPrefix (steps ++ [.change (.write fd n rc)]) (closeScript bs wr)) :
    steps = [.change (.create wr.opening.directory.rc fd)] ∧ fd ≤ 2147483647 := by
  have hit : Mutation.write fd n rc ∈ script bs wr := by
    rw [← omitClose_script]
    exact List.mem_filterMap.mpr ⟨.change (.write fd n rc),hp.subset (by simp),rfl⟩
  simp [script] at hit
  obtain ⟨started,rfl,rfl,rfl⟩ := hit
  have opened : Write.opened 3 wr.opening = true := by
    simp only [Write.started,Bool.and_eq_true] at started
    exact started.1
  obtain ⟨tried,bound⟩ := (opened_iff_create _).mp opened
  obtain ⟨tail,pos⟩ := hp
  simp [closeScript,beforeClose,tried,started] at pos
  exact ⟨only_second pos (by simp) (by simp [afterClose]),bound⟩

/-- Recover the actual handle and name immediately before every attempted
write, without inspecting the return word or assuming a full transfer. -/
theorem local_write
    (hp : List.IsPrefix (steps ++ [.change (.write fd n rc)]) (closeScript bs wr)) :
    ((steps.map (label a wr bs)).foldl (Local.apply f) ⟨d,none⟩).binding =
      some (fd,stage a wr) := by
  obtain ⟨rfl,bound⟩ := local_write_cut hp
  simp [label,Local.apply,bound]

/-- After either close attempt there is no further write on *any* fd. -/
theorem local_no_write_after_close {tail : List CloseStep} {handle result : Nat}
    (pos : closeScript bs wr = steps ++ .close handle result :: tail) :
    .change (.write fd n rc) ∉ tail := by
  intro hit
  obtain ⟨left,right,eq⟩ := List.mem_iff_append.mp hit
  have hp : List.IsPrefix ((steps ++ .close handle result :: left) ++ [.change (.write fd n rc)])
      (closeScript bs wr) := ⟨right,by simp [pos,eq,List.append_assoc]⟩
  have old : .close handle result ∈ steps ++ .close handle result :: left := by simp
  simp [(local_write_cut hp).1] at old

/-- Remove the last step of the prefix so the induction hypothesis and
the write cut both refer to the same complete history from the start. -/
theorem local_prefix (hp : List.IsPrefix steps (closeScript bs wr)) :
    ((steps.map (label a wr bs)).foldl (Local.apply f) ⟨d,none⟩).entries =
      (steps.filterMap omitClose).foldl (update a wr f) d := by
  rw [← List.reverse_reverse steps] at hp ⊢
  generalize steps.reverse = rev at hp ⊢
  induction rev with
  | nil => rfl
  | cons last rev ih =>
    rw [List.reverse_cons] at hp ⊢
    have prev := ih ((List.prefix_append ..).trans hp)
    rw [List.map_append,List.filterMap_append,List.foldl_append,List.foldl_append,← prev,
      List.map_singleton,List.foldl_cons,List.foldl_nil]
    cases last with
    | close fd rc =>
      rw [label,Local.apply]
      split
      · rfl
      · split <;> rfl
    | change m =>
      cases m with
      | write fd n rc =>
        rw [label,Local.apply,local_write hp]
        simp [omitClose,update]
      | create | rename | unlink =>
        simp [label,Local.apply,apply_ite Local.entries,omitClose,update]

private theorem guarded_binding (s : Local) (b : Bool) (m : Mutation) :
    ((((if b then [m] else []).map CloseStep.change).map (label a wr bs)).foldl
      (Local.apply f) s).binding =
    if b then (Local.apply f s (label a wr bs (.change m))).binding else s.binding := by
  cases b <;> rfl

/-- The fd still belongs to the stage at the stage-close site, even if
the first descriptor stat rejected the opened file and skipped the write. -/
theorem local_before_close (d : Directory) (f : Device) (a : Parts) (wr : WriteReplies) (bs : Bytes) :
    ((((beforeClose bs wr).map CloseStep.change).map (label a wr bs)).foldl
      (Local.apply f) ⟨d,none⟩).binding =
    if Write.opened 3 wr.opening then some (wr.opening.create.rc,stage a wr) else none := by
  have written (s : Local) (fd rc : Nat) :
      (Local.apply f s (.write fd bs rc)).binding = s.binding := by
    rw [Local.apply]
    split
    · rfl
    · split <;> rfl
  simp only [beforeClose,List.map_append,List.foldl_append,guarded_binding,label,written,ite_self]
  rw [Local.apply,apply_ite Local.binding]
  by_cases tried : creating wr.opening = true <;> simp [opened_iff_create,tried]

/-- The binding is already gone before name operations and parent release.
The close result plays no part in this local transition. -/
theorem local_stage_closed (d : Directory) (f : Device) (a : Parts) (wr : WriteReplies) (bs : Bytes) :
    ((((beforeClose bs wr).map CloseStep.change ++ (if Write.opened 3 wr.opening then
      [CloseStep.close wr.opening.create.rc wr.clean.close.rc] else [])).map (label a wr bs)).foldl
      (Local.apply f) ⟨d,none⟩).binding = none := by
  rw [List.map_append,List.foldl_append]
  split
  · rename_i opened
    rw [List.map_singleton,List.foldl_cons,List.foldl_nil,label,Local.apply,local_before_close,
      ite_eq_left opened]
    simp
  · rename_i missed
    rw [List.map_nil,List.foldl_nil,local_before_close,ite_eq_right missed]

theorem local_final (d : Directory) (f : Device) (a : Parts) (wr : WriteReplies) (bs : Bytes) :
    (((closeScript bs wr).map (label a wr bs)).foldl (Local.apply f) ⟨d,none⟩).binding = none := by
  have names (s : Local) :
      ((((afterClose bs wr).map CloseStep.change).map (label a wr bs)).foldl
        (Local.apply f) s).binding = s.binding := by
    simp only [afterClose,List.map_append,List.foldl_append,guarded_binding,label,Local.apply,
      apply_ite Local.binding,ite_self]
  rw [closeScript,List.map_append,List.foldl_append,List.map_append,List.foldl_append]
  by_cases parent : wr.opening.directory.rc ≤ 2147483647 <;>
    simp only [parent,↓reduceIte,List.map_singleton,List.map_nil,List.foldl_cons,List.foldl_nil,
      label,Local.apply,names,local_stage_closed]

end FormLang.Stage2.HostedFile.Journal
