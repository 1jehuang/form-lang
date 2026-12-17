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

private theorem cut {front back : List Action} (h : Records es (front ++ back)) :
    ∃ pre tail, es = pre ++ tail ∧ Records pre front ∧ Records tail back := by
  induction front generalizing es with
  | nil => exact ⟨[],es,rfl,.nil,h⟩
  | cons _ _ ih =>
    cases h with
    | cons head rest =>
      obtain ⟨pre,tail,rfl,left,right⟩ := ih rest
      exact ⟨_ :: pre,tail,rfl,.cons head left,right⟩

private theorem first_packs (h : Records es (Header.packs m a ++ Write.narrowActions m bs))
    (mode : m 50000 = 3) : ∀ e ∈ es, e.command = 5 := by
  intro e mem
  obtain ⟨op,occurs,record⟩ := h.action mem
  cases record with
  | pack => rfl
  | _ =>
    by_cases empty : m 50003 / m 50004 = 0 <;>
      simp [Header.packs,Path.packs,mode,Write.narrowActions,empty] at occurs

private theorem parent_actions (prep : HostPath.prepare m = some (a,bs)) (mode : m 50000 = 3) :
    ∃ tail, HostedFile.actions m rd wr = (Header.packs m a ++ Write.narrowActions m bs) ++
      .meta .directory wr.opening.directory :: tail ∧
      (2147483647 < wr.opening.directory.rc → tail = []) := by
  simp only [HostedFile.actions,(prepared prep).1,prep,mode,show ¬3 ≤ 2 by decide,ite_false,
    Write.actions,Write.directoryActions,Write.openActions,Open.checkActions,
    List.append_assoc,List.cons_append]
  refine ⟨_,rfl,?_⟩
  intro bad
  simp [bad,Write.afterOpen,Write.started,Write.opened,Write.named,Nat.not_le.mpr bad]

/-- Directory open is the first syscall, after just the pack commands.
If its unsigned return fails the fd guard, it is also the last event. -/
theorem parent_order (post : Post m rd wr t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) :
    ∃ pre dir tail, es = pre ++ dir :: tail ∧ ParentOpenAt dir wr.opening.directory ∧
      (∀ e ∈ pre, e.command = 5) ∧ (2147483647 < dir.after 9987 → tail = []) := by
  obtain ⟨_,eq,failed⟩ := parent_actions (rd := rd) (wr := wr) prep mode
  have records := post.records
  rw [eq] at records
  obtain ⟨pre,_,rfl,head,rest⟩ := cut records
  cases rest with
  | cons one rest =>
    have dir := parent_at one
    refine ⟨pre,_,_,rfl,dir,first_packs head mode,?_⟩
    rw [dir.result]
    intro bad
    rw [failed bad] at rest
    cases rest
    rfl

theorem parent_open (post : Post m rd wr t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) :
    ∃ pre dir tail, es = pre ++ dir :: tail ∧ ParentOpenAt dir wr.opening.directory := by
  obtain ⟨pre,dir,tail,eq,one,_⟩ := parent_order post prep mode
  exact ⟨pre,dir,tail,eq,one⟩

structure PriorAt (e : Event) (p : Nat) (r : Reply) : Prop where
  record : Recorded e (.meta (.target p) r)
  command : e.command = 4
  port : e.before 9999 = 4
  number : e.before 9980 = 262
  parent : e.before 9981 = p
  pointer : e.before 9982 = addr 52000
  buffer : e.before 9983 = addr 54000
  flags : e.before 9984 = 256
  result : e.after 9987 = r.rc
  words : ∀ i < 18, e.after (54000+i) = r.words (54000+i)

structure RandomAt (e : Event) (r : Reply) : Prop where
  record : Recorded e (.meta .random r)
  command : e.command = 4
  port : e.before 9999 = 4
  number : e.before 9980 = 318
  pointer : e.before 9981 = addr 55000
  count : e.before 9982 = 16
  flags : e.before 9983 = 0
  result : e.after 9987 = r.rc
  words : ∀ i < 2, e.after (55000+i) = r.words (55000+i)

private theorem prior_at (h : Recorded e (.meta (.target p) r)) : PriorAt e p r := by
  cases h with
  | «meta» s _ _ args =>
    obtain ⟨nr,parent,ptr,buffer,flags,_⟩ := Call.mk.inj args
    exact ⟨.meta s r _ args,rfl,rfl,nr,parent,ptr,buffer,flags,rfl,
      fun i hi => sys_stat r (.inr nr) (by omega) (by omega)⟩

/-- Read the target admission guard directly from the returned mode and RAX. -/
theorem PriorAt.guard (h : PriorAt e p r) (proceed : Open.proceed 3 r = true) :
    e.after 9987 = Stat.enoent ∨ (e.after 9987 = 0 ∧
      32768 ≤ e.after 54003 % 2^32 ∧ e.after 54003 % 2^32 < 36864) := by
  have mode : e.after 54003 = r.words 54003 := h.words 3 (by decide)
  rw [h.result,mode]
  rw [Open.proceed] at proceed
  split at proceed
  · rename_i regular
    exact .inr ((LinuxMetadata.regular_iff ..).mp regular)
  · exact .inl (of_decide_eq_true proceed)

private theorem random_at (h : Recorded e (.meta .random r)) : RandomAt e r := by
  cases h with
  | «meta» s _ _ args =>
    obtain ⟨nr,ptr,count,flags,_⟩ := Call.mk.inj args
    refine ⟨.meta s r _ args,rfl,rfl,nr,ptr,count,flags,rfl,?_⟩
    change s.mem 9980 = 318 at nr
    intro i hi
    simp [sys,kernel,Isa.upd,nr,show 55000+i ≠ 9987 by omega,show 55000+i < 55002 by omega]

theorem RandomAt.bytes_eq (h : RandomAt e r) : bytes e.after 55000 16 = bytes r.words 55000 16 :=
  HostedFile.bytes_eq h.words

structure NamingAt (o : OpenReplies) (pre : List Event) (dir prior : Event) (gap : List Event)
    (rnd : Event) : Prop where
  packs : ∀ e ∈ pre, e.command = 5
  directory : ParentOpenAt dir o.directory
  bound : dir.after 9987 ≤ 2147483647
  target : PriorAt prior (dir.after 9987) o.prior
  guard : prior.after 9987 = Stat.enoent ∨ (prior.after 9987 = 0 ∧
    32768 ≤ prior.after 54003 % 2^32 ∧ prior.after 54003 % 2^32 < 36864)
  decode : Records gap (if prior.after 9987 = 0 then [.unpack 55000 54003 1 4] else [])
  random : RandomAt rnd o.random

def stagePack (a : Parts) (seed : Bytes) : Action :=
  let src := if a.name.head? = some 46 then 56001 else 56000
  .pack 53000 src (56042 - src + 1) 1 (HostPath.stageName a.name seed ++ [0])

/-- The bytes used here come from the earlier getrandom *event*, not from
the create reply. No freshness, entropy or success of creation is assumed. -/
structure StageNameAt (a : Parts) (o : OpenReplies) (rnd unpack pack e : Event) : Prop where
  full : rnd.after 9987 = 16
  unpacked : Recorded unpack (.unpack 55100 55000 16 1)
  packed : Recorded pack (stagePack a (bytes rnd.after 55000 16))
  stage : Write.stage a o = HostPath.stageName a.name (bytes rnd.after 55000 16)
  create : CreateAt e o.directory.rc o.create
  name : bytes e.before 53000 ((HostPath.stageName a.name (bytes rnd.after 55000 16)).length + 1) =
    HostPath.stageName a.name (bytes rnd.after 55000 16) ++ [0]

private theorem random_actions (prep : HostPath.prepare m = some (a,bs)) (mode : m 50000 = 3)
    (named : Write.named 3 wr.opening = true) :
    ∃ tail, HostedFile.actions m rd wr = (Header.packs m a ++ Write.narrowActions m bs) ++
      .meta .directory wr.opening.directory ::
      .meta (.target wr.opening.directory.rc) wr.opening.prior ::
      ((if wr.opening.prior.rc = 0 then [.unpack 55000 54003 1 4] else []) ++
       .meta .random wr.opening.random :: tail) ∧
      (wr.opening.random.rc ≠ 16 → tail = Clean.releaseOps wr.opening.directory.rc wr.clean) ∧
      (wr.opening.random.rc = 16 → ∃ rest, tail = .unpack 55100 55000 16 1 ::
        stagePack a (bytes wr.opening.random.words 55000 16) ::
        .meta (.create wr.opening.directory.rc) wr.opening.create :: rest) := by
  have valid := Nat.not_lt.mpr (of_decide_eq_true named).1
  simp only [HostedFile.actions,(prepared prep).1,prep,mode,show ¬3 ≤ 2 by decide,ite_false,
    Write.actions,Write.directoryActions,Write.openActions,Open.checkActions,valid,statActions,
    named,ite_true,Write.nameActions,List.append_assoc,List.cons_append]
  refine ⟨_,rfl,?_,?_⟩
  · intro short
    simp [short,Write.afterOpen,Write.started,Write.opened,valid]
  · intro full
    simp only [full,ne_eq,not_true_eq_false,ite_false,Open.createActions,List.cons_append,
      List.nil_append]
    exact ⟨_,rfl⟩

/-- The short/error and full-count continuations are selected by actual
RAX. The former has just the parent release. The latter starts with three
consecutive events, even if the exclusive stage creation itself fails. -/
theorem random_order (post : Post m rd wr t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (named : Write.named 3 wr.opening = true) :
    ∃ pre dir prior gap rnd tail, es = pre ++ dir :: prior :: (gap ++ rnd :: tail) ∧
      NamingAt wr.opening pre dir prior gap rnd ∧
      (rnd.after 9987 ≠ 16 → ∃ release, tail = [release] ∧
        CloseAt release (.meta (.release wr.opening.directory.rc) wr.clean.release)
          wr.opening.directory.rc wr.clean.release.rc) ∧
      (rnd.after 9987 = 16 → ∃ unpack pack e rest, tail = unpack :: pack :: e :: rest ∧
        StageNameAt a wr.opening rnd unpack pack e) := by
  obtain ⟨bound,proceed⟩ := of_decide_eq_true named
  obtain ⟨_,eq,short,full⟩ := random_actions (rd := rd) prep mode named
  have records := post.records
  rw [eq] at records
  obtain ⟨pre,_,layout,head,rest⟩ := cut records
  rcases rest with _ | @⟨dir,_,_,_,one,rest⟩
  rcases rest with _ | @⟨prior,_,_,_,two,rest⟩
  obtain ⟨gap,_,rfl,decode,rest⟩ := cut rest
  rcases rest with _ | @⟨rnd,_,tail,_,three,rest⟩
  have parent := parent_at one
  have target := prior_at two
  have random := random_at three
  refine ⟨pre,dir,prior,gap,rnd,tail,layout,?_,?_,?_⟩
  · refine ⟨first_packs head mode,parent,?_,?_,target.guard proceed,?_,random⟩
    · rwa [parent.result]
    · rwa [parent.result]
    · rwa [target.result]
  · rw [random.result]
    intro miss
    rw [short miss,Clean.releaseOps] at rest
    cases rest with
    | cons record done =>
      cases done
      exact ⟨_,rfl,identify_close record rfl⟩
  · intro hit
    obtain ⟨_,continuation⟩ := full (random.result.symm.trans hit)
    rw [continuation] at rest
    rcases rest with _ | @⟨unpack,_,_,_,unpacked,rest⟩
    rcases rest with _ | @⟨pack,_,_,_,packed,rest⟩
    rcases rest with _ | @⟨e,_,tail,_,opened,_⟩
    have create := create_at opened
    have mem : e ∈ es := by simp [layout]
    have stored := (post.written a bs prep e mem create.command).sibling
      ⟨create.pointer,.inl create.number⟩
    refine ⟨unpack,pack,e,tail,rfl,hit,unpacked,?_,?_,create,?_⟩
    · rwa [random.bytes_eq]
    · rw [random.bytes_eq]; rfl
    · rw [random.bytes_eq]; exact stored

variable {left right : List Event} {fd : Nat}

/-- Creation, if attempted, is the first mutation. No later part of the
journal can supply another create even when all return words coincide. -/
theorem create_first (post : Post m rd wr t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (pos : es = left ++ e :: right) (hit : packet e = some (.create p fd)) :
    creating wr.opening = true ∧ p = wr.opening.directory.rc ∧ fd = wr.opening.create.rc ∧
      left.filterMap packet = [] := by
  have mem : e ∈ es := pos.symm ▸ List.mem_append_right _ (.head _)
  have tried := List.mem_filterMap.mpr ⟨_,mem,hit⟩
  have hist := (packets post.records).trans (script_eq prep mode)
  simp [hist,script] at tried
  obtain ⟨created,rfl,rfl⟩ := tried
  refine ⟨created,rfl,rfl,?_⟩
  cases earlier : left.filterMap packet with
  | nil => rfl
  | cons x xs =>
    simp only [pos,List.filterMap_append,earlier,List.filterMap_cons,hit,List.cons_append,
      script,created,ite_true,List.nil_append] at hist
    have later : Mutation.create wr.opening.directory.rc wr.opening.create.rc ∈ xs ++
        .create wr.opening.directory.rc wr.opening.create.rc :: right.filterMap packet :=
      List.mem_append_right _ (.head _)
    rw [(List.cons.inj hist).2] at later
    simp at later

theorem create_unique {left' right' : List Event} {e' : Event} {p' fd' : Nat}
    (post : Post m rd wr t es) (prep : HostPath.prepare m = some (a,bs)) (mode : m 50000 = 3)
    (pos : es = left ++ e :: right) (hit : packet e = some (.create p fd))
    (pos' : es = left' ++ e' :: right') (hit' : packet e' = some (.create p' fd')) :
    left = left' ∧ e = e' ∧ right = right' := by
  have eq := pos.symm.trans pos'
  suffices same : left = left' by
    rw [same] at eq
    exact ⟨same,List.cons.inj (List.append_cancel_left eq)⟩
  rcases List.append_eq_append_iff.mp eq with ⟨xs,h,k⟩ | ⟨xs,h,k⟩
  · cases xs with
    | nil => simp [h]
    | cons _ _ =>
      have early : e ∈ left' := by rw [h,(List.cons.inj k).1]; simp
      have bad := List.mem_filterMap.mpr ⟨_,early,hit⟩
      rw [(create_first post prep mode pos' hit').2.2.2] at bad
      contradiction
  · cases xs with
    | nil => simp [h]
    | cons _ _ =>
      have early : e' ∈ left := by rw [h,(List.cons.inj k).1]; simp
      have bad := List.mem_filterMap.mpr ⟨_,early,hit'⟩
      rw [(create_first post prep mode pos hit).2.2.2] at bad
      contradiction

/-- At this very create occurrence, recover the parent and prior lookup,
then the full getrandom response and the two transfers immediately before
the create. The create may fail, and its reply is not needed to name it. -/
theorem random_before_create (post : Post m rd wr t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (pos : es = left ++ e :: right) (hit : packet e = some (.create p fd)) :
    ∃ pre dir prior gap rnd unpack pack, left = pre ++ dir :: prior :: (gap ++ [rnd,unpack,pack]) ∧
      NamingAt wr.opening pre dir prior gap rnd ∧ StageNameAt a wr.opening rnd unpack pack e ∧
      dir.after 9987 = p ∧ e.after 9987 = fd := by
  obtain ⟨created,rfl,rfl,_⟩ := create_first post prep mode pos hit
  obtain ⟨named,full⟩ := Bool.and_eq_true_iff.mp created
  obtain ⟨pre,dir,prior,gap,rnd,_,layout,naming,_,reach⟩ := random_order post prep mode named
  obtain ⟨unpack,pack,other,rest,rfl,name⟩ := reach (naming.random.result.trans (beq_iff_eq.mp full))
  have split : es = (pre ++ dir :: prior :: (gap ++ [rnd,unpack,pack])) ++ other :: rest := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using layout
  obtain ⟨same,rfl,_⟩ := create_unique post prep mode pos hit split name.create.packet
  exact ⟨pre,dir,prior,gap,rnd,unpack,pack,same,naming,name,naming.directory.result,name.create.result⟩

/-- The sibling's 32 lowercase hex digits retain all sixteen observed bytes,
including leading zeros. Nothing here promises a fresh or unoccupied name. -/
theorem StageNameAt.suffix {o : OpenReplies} {rnd unpack pack : Event}
    (h : StageNameAt a o rnd unpack pack e) :
    let seed := bytes rnd.after 55000 16
    let suffix := HostPath.hex seed
    HostPath.key (Write.stage a o) = HostFile.sibling (HostPath.key a.name) (HostPath.key suffix) ∧
      suffix.length = 32 ∧ (∀ b ∈ suffix, HostPath.LowerHex b) ∧ HostPath.unhex suffix = seed := by
  rw [h.stage]
  exact ⟨HostPath.key_stageName ..,(HostPath.hex_exact (bytes_length ..)).2⟩

/-- The two intervening commands unpack the sixteen-byte window and pack
the sibling. The observed pack output and create input agree on the entire
name, including the terminator. No general inter-event RAM frame is used. -/
theorem StageNameAt.transfers {o : OpenReplies} {rnd unpack pack : Event}
    (h : StageNameAt a o rnd unpack pack e) :
    unpack.command = 6 ∧ unpack.before 9995 = 55100 ∧ unpack.before 9996 = 55000 ∧
    unpack.before 9997 = 16 ∧ unpack.before 9998 = 1 ∧ pack.command = 5 ∧ pack.before 9995 = 53000 ∧
    bytes pack.after 53000 ((Write.stage a o).length + 1) =
      bytes e.before 53000 ((Write.stage a o).length + 1) := by
  rw [h.stage,h.name]
  cases h.unpacked with
  | unpack u _ =>
    cases h.packed with
    | @pack s _ _ _ _ _ args data _ =>
      refine ⟨rfl,u.dst_eq,u.src_eq,u.count_eq,u.width_eq,rfl,args.dst_eq,?_⟩
      rw [args.pack_after (by split <;> decide) data]
      have stored := bytes_putBytes (Isa.upd s.mem 9999 5) 53000
        (HostPath.stageName a.name (bytes rnd.after 55000 16) ++ [0])
      rwa [List.length_append,List.length_singleton] at stored

end FormLang.Stage2.HostedFile.Journal
