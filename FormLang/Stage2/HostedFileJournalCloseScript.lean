import FormLang.Stage2.HostedFileJournalClose

/-!
# Interleaving the publication journal with the two ABI close sites

The stream is selected from actual commands and words. A close does not
carry a role bit. The two cuts of `stage_close_order` supply its role.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPort (Event)
open HostPath (Parts)

inductive CloseStep where
  | change (x : Mutation)
  | close (fd rc : Nat)
  deriving DecidableEq

def closeStep (e : Event) : Option CloseStep :=
  match closePacket e with
  | some (fd,rc) => some (.close fd rc)
  | none => (packet e).map .change

def closeScript (bs : Bytes) (w : WriteReplies) : List CloseStep :=
  let p := w.opening.directory.rc
  (beforeClose bs w).map .change ++
  (if Write.opened 3 w.opening then [.close w.opening.create.rc w.clean.close.rc] else []) ++
  (afterClose bs w).map .change ++
  (if p ≤ 2147483647 then [.close p w.clean.release.rc] else [])

variable {m : Mem} {a : Parts} {bs : Bytes} {rd : ReadReplies} {w : WriteReplies} {t : St}
  {es : List Event} {e : Event}

theorem CloseAt.step {op : Action} {fd rc : Nat} (h : CloseAt e op fd rc) :
    closeStep e = some (.close fd rc) := by
  rw [closeStep,h.packet]

private theorem without_close (none : es.filterMap closePacket = []) :
    es.filterMap closeStep = (es.filterMap packet).map CloseStep.change := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases hit : closePacket e with
    | some => simp [hit] at none
    | none =>
      rw [List.filterMap_cons,hit] at none
      cases observed : packet e <;> simp [closeStep,hit,observed,ih none]

private theorem parent_of_opened (opened : Write.opened 3 w.opening = true) :
    w.opening.directory.rc ≤ 2147483647 := by
  simp only [Write.opened,Write.named,Bool.and_eq_true,decide_eq_true_eq] at opened
  exact opened.1.1

/-- No response is required to be a success. The original event cuts keep
all attempted name changes in order, even failed rename followed by unlink. -/
theorem closeScript_eq (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) : es.filterMap closeStep = closeScript bs w := by
  by_cases opened : Write.opened 3 w.opening = true
  · obtain ⟨pre,close,mid,release,eq,one,last,left,right,before,after⟩ :=
      stage_close_order post prep mode opened
    simp [closeScript,eq,one.step,last.step,without_close left,without_close right,before,after,
      opened,parent_of_opened opened,List.append_assoc]
  · have after : afterClose bs w = [] := by simp [afterClose,moving,cleaning,Write.started,opened]
    have hist := (packets post.records).trans (script_eq prep mode)
    rw [script_split,after,List.append_nil] at hist
    by_cases parent : w.opening.directory.rc ≤ 2147483647
    · obtain ⟨pre,release,eq,last,earlier⟩ := release_last post prep mode parent
      rw [ite_eq_right opened] at earlier
      simp [eq,recorded last.record,mutation] at hist
      simp [closeScript,eq,last.step,without_close earlier,hist,opened,parent,after]
    · have quiet := closes_eq post prep mode
      rw [ite_eq_right opened,ite_eq_right parent,List.append_nil] at quiet
      simp [closeScript,without_close quiet,hist,opened,parent,after]

/-- Even before identity capture, a rejected initial fstat closes the fd,
then attempts unlink, then releases the directory. No retry or write. -/
theorem initial_failure_script (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (opened : Write.opened 3 w.opening = true)
    (bad : w.opening.initial.regular = false) :
    es.filterMap closeStep = [.change (.create w.opening.directory.rc w.opening.create.rc),
      .close w.opening.create.rc w.clean.close.rc,
      .change (.unlink w.opening.directory.rc w.clean.unlink.rc),
      .close w.opening.directory.rc w.clean.release.rc] := by
  rw [closeScript_eq post prep mode]
  simp [closeScript,beforeClose,afterClose,((opened_iff_create _).mp opened).1,
    moving,cleaning,Write.started,bad,opened,parent_of_opened opened]

/-- A failed stage close excludes rename but does not suppress cleanup.
After identity capture, unlink still requires a matching fresh inspection. -/
theorem failed_close_script (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (opened : Write.opened 3 w.opening = true) (failure : w.clean.close.rc ≠ 0) :
    es.filterMap closeStep = (beforeClose bs w).map CloseStep.change ++
      [.close w.opening.create.rc w.clean.close.rc] ++
      (if !w.opening.initial.regular || Clean.same w.opening.initial.fields.id w.clean.inspect
       then [.change (.unlink w.opening.directory.rc w.clean.unlink.rc)] else []) ++
      [.close w.opening.directory.rc w.clean.release.rc] := by
  rw [closeScript_eq post prep mode]
  simp [closeScript,afterClose,moving,cleaning,failure,opened,parent_of_opened opened,
    apply_ite (List.map CloseStep.change)]

private theorem locate_after {pre tail left right : List Event}
    (split : pre ++ tail = left ++ e :: right) (absent : e ∉ pre) :
    ∃ seen, left = pre ++ seen ∧ tail = seen ++ e :: right := by
  induction pre generalizing left with
  | nil => exact ⟨left,rfl,split⟩
  | cons head pre ih =>
    cases left with
    | nil =>
      cases split
      exact (absent List.mem_cons_self).elim
    | cons _ left =>
      obtain ⟨rfl,rest⟩ := List.cons.inj split
      obtain ⟨seen,rfl,eq⟩ := ih rest (fun mem => absent (List.mem_cons_of_mem _ mem))
      exact ⟨seen,rfl,eq⟩

private theorem locate_before {pre tail left right : List Event}
    (split : pre ++ tail = left ++ e :: right) (absent : e ∉ tail) :
    ∃ later, right = later ++ tail ∧ pre = left ++ e :: later := by
  have rev : tail.reverse ++ pre.reverse = right.reverse ++ e :: left.reverse := by
    simpa [List.append_assoc] using congrArg List.reverse split
  obtain ⟨seen,eq,rest⟩ := locate_after rev (by simpa using absent)
  exact ⟨seen.reverse,by simpa using congrArg List.reverse eq,
    by simpa [List.append_assoc] using congrArg List.reverse rest⟩

private theorem quiet_before {pre tail left right : List Event}
    (split : pre ++ tail = left ++ e :: right) (quiet : pre.filterMap closePacket = [])
    (absent : e ∉ tail) : left.filterMap closePacket = [] := by
  obtain ⟨_,_,eq⟩ := locate_before split absent
  rw [eq,List.filterMap_append] at quiet
  exact (List.append_eq_nil_iff.mp quiet).1

/-- Use the parent and return words of the actual create occurrence.
Failure leaves just the parent to close. Success adds one earlier stage
close even if the initial descriptor stat or close itself fails. -/
theorem closes_after_create (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) {left right : List Event} {p fd : Nat}
    (pos : es = left ++ e :: right) (hit : packet e = some (.create p fd)) :
    left.filterMap closePacket = [] ∧ right.filterMap closePacket =
      (if fd ≤ 2147483647 then [(fd,w.clean.close.rc)] else []) ++ [(p,w.clean.release.rc)] := by
  have occurs : e ∈ es := pos.symm ▸ List.mem_append_right _ (.head _)
  have tried : Mutation.create p fd ∈ es.filterMap packet := List.mem_filterMap.mpr ⟨_,occurs,hit⟩
  rw [packets post.records,script_eq prep mode] at tried
  simp [script] at tried
  obtain ⟨created,rfl,rfl⟩ := tried
  have parent : w.opening.directory.rc ≤ 2147483647 := by
    simp only [creating,Write.named,Bool.and_eq_true,decide_eq_true_eq] at created
    exact created.1.1
  have skip : closePacket e = none := by
    unfold closePacket
    split
    · rename_i h
      simp [packet,h.1,h.2] at hit
    · rfl
  have prior : left.filterMap closePacket = [] := by
    by_cases opened : Write.opened 3 w.opening = true
    · obtain ⟨pre,close,mid,release,eq,one,last,quiet,_,_,after⟩ := stage_close_order post prep mode opened
      apply quiet_before (eq.symm.trans pos) quiet
      rw [List.mem_cons,List.mem_append,List.mem_singleton]
      rintro (rfl | mem | rfl)
      · simp [one.packet] at skip
      · have found := List.mem_filterMap.mpr ⟨_,mem,hit⟩
        simp [after,afterClose] at found
      · simp [last.packet] at skip
    · obtain ⟨pre,release,eq,last,quiet⟩ := release_last post prep mode parent
      rw [ite_eq_right opened] at quiet
      apply quiet_before (eq.symm.trans pos) quiet
      rw [List.mem_singleton]
      rintro rfl
      simp [last.packet] at skip
  have all := closes_eq post prep mode
  rw [pos,List.filterMap_append,prior,List.nil_append,List.filterMap_cons,skip] at all
  exact ⟨prior,by simpa [opened_iff_create,created,parent] using all⟩

/-- At *any* reached rename or cleanup occurrence, recover the close on
each side of that very occurrence. Only rename needs a successful close. -/
theorem name_attempt_bounds (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) {left right : List Event} {p rc : Nat}
    (pos : es = left ++ e :: right)
    (hit : packet e = some (.rename p rc) ∨ packet e = some (.unlink p rc)) :
    Write.opened 3 w.opening = true ∧ (packet e = some (.rename p rc) → w.clean.close.rc = 0) ∧
    ∃ pre close seen future release, left = pre ++ close :: seen ∧ right = future ++ [release] ∧
      CloseAt close (.io .close w.opening.create.rc bs.length w.clean.close)
        w.opening.create.rc w.clean.close.rc ∧
      CloseAt release (.meta (.release w.opening.directory.rc) w.clean.release)
        w.opening.directory.rc w.clean.release.rc := by
  have attempt {xs : List Event} (mem : e ∈ xs) :
      Mutation.rename p rc ∈ xs.filterMap packet ∨ Mutation.unlink p rc ∈ xs.filterMap packet :=
    hit.imp (fun h => List.mem_filterMap.mpr ⟨_,mem,h⟩) (fun h => List.mem_filterMap.mpr ⟨_,mem,h⟩)
  have occurs : e ∈ es := pos.symm ▸ List.mem_append_right _ (.head _)
  have hist := (packets post.records).trans (script_eq prep mode)
  have opened : Write.opened 3 w.opening = true := by
    by_cases ok : Write.opened 3 w.opening = true
    · exact ok
    have tried := attempt occurs
    simp [hist,script,moving,cleaning,Write.started,ok] at tried
  refine ⟨opened,?_,?_⟩
  · intro rename
    by_cases ok : w.clean.close.rc = 0
    · exact ok
    have tried : Mutation.rename p rc ∈ es.filterMap packet :=
      List.mem_filterMap.mpr ⟨_,occurs,rename⟩
    simp [hist,script,moving,ok] at tried
  obtain ⟨pre,close,mid,release,eq,one,last,_,_,before,_⟩ := stage_close_order post prep mode opened
  have apart {f : Event} (skip : packet f = none) : e ≠ f := by
    intro same
    simp [same,skip] at hit
  have first : e ∉ pre ++ [close] := by
    simp only [List.mem_append,List.mem_singleton]
    rintro (mem | same)
    · have tried := attempt mem
      simp [before,beforeClose] at tried
    · exact apart (recorded one.record) same
  have layout : (pre ++ [close]) ++ (mid ++ [release]) = left ++ e :: right := by
    simpa only [List.append_assoc,List.singleton_append] using eq.symm.trans pos
  obtain ⟨seen,past,rest⟩ := locate_after layout first
  have ne := apart (recorded last.record)
  obtain ⟨future,later,_⟩ := locate_before rest (by simp [ne])
  exact ⟨pre,close,seen,future,release,by simpa [List.append_assoc] using past,later,one,last⟩

end FormLang.Stage2.HostedFile.Journal
