import FormLang.Stage2.HostedFileJournalCloseScript

/-!
# Opening a prepared mode-3 publication

These are facts about the issued commands and returned memory, not about the
OS interpretation of descriptors, randomness, or pathname resolution. In
particular the unused argument bank of a transfer is not a syscall.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPath (Parts)
open HostPort (Event)
open LinuxPort (Call addr)

structure ParentOpenAt (e : Event) (r : Reply) : Prop where
  record : Recorded e (.meta .directory r)
  command : e.command = 4
  port : e.before 9999 = 4
  number : e.before 9980 = 257
  cwd : e.before 9981 = LinuxMetadata.atCwd
  pointer : e.before 9982 = addr 51000
  flags : e.before 9983 = 589824
  result : e.after 9987 = r.rc

structure CreateAt (e : Event) (p : Nat) (r : Reply) : Prop where
  record : Recorded e (.meta (.create p) r)
  command : e.command = 4
  port : e.before 9999 = 4
  number : e.before 9980 = 257
  parent : e.before 9981 = p
  pointer : e.before 9982 = addr 53000
  flags : e.before 9983 = 524482
  permissions : e.before 9984 = 384
  result : e.after 9987 = r.rc

variable {e : Event} {op : Action} {p : Nat} {r : Reply}
  {m : Mem} {rd : ReadReplies} {wr : WriteReplies} {t : St} {es : List Event}
  {a : Parts} {bs : Bytes}

private theorem parent_at (h : Recorded e (.meta .directory r)) : ParentOpenAt e r := by
  cases h with
  | «meta» s _ _ args =>
    obtain ⟨nr,cwd,ptr,flags,_⟩ := Call.mk.inj args
    exact ⟨.meta s r _ args,rfl,rfl,nr,cwd,ptr,flags,rfl⟩

private theorem create_at (h : Recorded e (.meta (.create p) r)) : CreateAt e p r := by
  cases h with
  | «meta» s _ _ args =>
    obtain ⟨nr,parent,ptr,flags,perms,_⟩ := Call.mk.inj args
    exact ⟨.meta s r _ args,rfl,rfl,nr,parent,ptr,flags,perms,rfl⟩

theorem CreateAt.packet (h : CreateAt e p r) : packet e = some (.create p r.rc) :=
  recorded h.record

/-- Keep *all* openat sites, including read opens. Retain the exclusive
rename site too: the ordinary mutation projection merges syscall 264 and 316. -/
private def openRole : Action → Option Action
  | x@(.meta (.openRead _) _) | x@(.meta .directory _) | x@(.meta (.create _) _)
  | x@(.meta (.rename _ .exclusive) _) => some x
  | _ => none

private theorem selected (h : Recorded e op) (cmd : e.command = 4)
    (nr : e.before 9980 = 257 ∨ e.before 9980 = 316) : openRole op = some op := by
  cases h with
  | pack | unpack => cases cmd
  | «meta» s r site args =>
    have eq : (sys s r).before 9980 = (LinuxMetadata.call s.mem site).number :=
      congrArg Call.number args
    rw [eq] at nr
    cases site with
    | rename _ mode => cases mode <;> first | rfl | (rcases nr with h | h <;> cases h)
    | _ => first | rfl | (rcases nr with h | h <;> cases h)
  | io s r site fd size args =>
    have eq : (sys s r).before 9980 = (ioCall s.mem fd size site).number :=
      congrArg Call.number args
    rw [eq] at nr
    cases site <;> rcases nr with h | h <;> cases h

private theorem after_open (bs : Bytes) (wr : WriteReplies) :
    (Write.afterOpen 3 bs wr).filterMap openRole = [] := by
  have clean (p id c) : (Clean.cleanupOps p id c).filterMap openRole = [] := by
    cases id <;> simp [Clean.cleanupOps,Clean.unlinkOps,Clean.releaseOps,statActions,
      apply_ite (List.filterMap openRole),List.filterMap_cons,openRole]
  simp [Write.afterOpen,Write.dataActions,Write.afterData,Write.handles,writeMode,
    Commit.actions,Commit.siblingOps,Commit.targetOps,Commit.renameOps,Commit.cleanup,
    Clean.abortOps,Clean.closeOps,clean,Clean.releaseOps,
    statActions,apply_ite (List.filterMap openRole),List.filterMap_cons,openRole]

private theorem open_roles (prep : HostPath.prepare m = some (a,bs)) (mode : m 50000 = 3) :
    (HostedFile.actions m rd wr).filterMap openRole =
      .meta .directory wr.opening.directory :: (if creating wr.opening then
        [.meta (.create wr.opening.directory.rc) wr.opening.create] else []) := by
  by_cases named : Write.named 3 wr.opening = true <;>
    simp [HostedFile.actions,(prepared prep).1,prep,mode,Header.packs,Path.packs,Write.actions,
      Write.narrowActions,Write.directoryActions,after_open,Write.openActions,Open.checkActions,
      Write.nameActions,Open.createActions,statActions,apply_ite (List.filterMap openRole),
      List.filterMap_cons,openRole,creating,named]

/-- The raw number selects a site from the actual schedule. Neither the
pointer nor the flags (nor the service's success) are premises. -/
theorem open_role (post : Post m rd wr t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (mem : e ∈ es) (cmd : e.command = 4)
    (nr : e.before 9980 = 257 ∨ e.before 9980 = 316) :
    ParentOpenAt e wr.opening.directory ∨ CreateAt e wr.opening.directory.rc wr.opening.create := by
  obtain ⟨op,occurs,record⟩ := post.records.action mem
  have found := List.mem_filterMap.mpr ⟨op,occurs,selected record cmd nr⟩
  rw [open_roles prep mode,List.mem_cons] at found
  rcases found with rfl | hit
  · exact .inl (parent_at record)
  · split at hit
    · cases List.mem_singleton.mp hit
      exact .inr (create_at record)
    · contradiction

theorem open_at (post : Post m rd wr t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (mem : e ∈ es) (cmd : e.command = 4) (nr : e.before 9980 = 257) :
    (e.before 9982 = LinuxPort.addr 51000 ∧ e.before 9983 = 589824) ∨
    (e.before 9982 = LinuxPort.addr 53000 ∧ e.before 9983 = 524482 ∧ e.before 9984 = 384) := by
  rcases open_role post prep mode mem cmd (.inl nr) with dir | stage
  · exact .inl ⟨dir.pointer,dir.flags⟩
  · exact .inr ⟨stage.pointer,stage.flags,stage.permissions⟩

theorem no_exclusive (post : Post m rd wr t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (mem : e ∈ es) (cmd : e.command = 4) : e.before 9980 ≠ 316 := by
  intro nr
  rcases open_role post prep mode mem cmd (.inr nr) with dir | stage
  · cases dir.number.symm.trans nr
  · cases stage.number.symm.trans nr

end FormLang.Stage2.HostedFile.Journal
