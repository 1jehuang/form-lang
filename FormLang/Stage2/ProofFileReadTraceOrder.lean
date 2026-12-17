import FormLang.Stage2.HostedFileJournalPacket

/-!
# The complete command-4 subsequence of a slot-20 read

The projection keeps the syscall number even for an unexpected syscall.
Only the arguments used by the reader are decoded. The observation of RAM
is not a claim that the kernel wrote it, that the metadata is true, or that
an attempted close released a resource.
-/
namespace FormLang.Stage2.HostedFile.Read
open Artifact (Bytes)
open HostPath (Parts)
open HostPort (Event)
open LinuxPort (Call addr)
open LinuxMetadata (atCwd Fields)

inductive Image where
  | stat (fields : Fields)
  | buffer (bs : Bytes)
  | none

structure Packet where
  number : Nat
  args : List Nat
  rc : Nat
  image : Image

def fields (m : Mem) : Fields := ⟨(m 54000, m 54001), m 54003 % 2^32, m 54006⟩

/-- Inspect a successful stat or the prefix indicated by a bounded read
return, including a possible overrun byte. Never use an errno as a length. -/
def image (nr n rc : Nat) (m : Mem) : Image :=
  if nr = 0 then
    if rc ≤ n ∧ n ≤ 8388609 then .buffer (bytes m 10000000 rc) else .none
  else if (nr = 5 ∨ nr = 262) ∧ rc = 0 then .stat (fields m) else .none

/-- `openat` has no mode argument on this path. Trailing registers are
live values and need not be zero. -/
def used (q : Call) : List Nat :=
  match q.number with
  | 262 => [q.arg1, q.arg2, q.arg3, q.arg4]
  | 257 | 0 => [q.arg1, q.arg2, q.arg3]
  | 5 => [q.arg1, q.arg2]
  | 3 => [q.arg1]
  | _ => []

def capture (q : Call) (rc : Nat) (m : Mem) : Packet :=
  ⟨q.number, used q, rc, image q.number q.arg3 rc m⟩

def packet (e : Event) : Option Packet :=
  if e.command = 4 then some (capture (call e.before) (e.after 9987) e.after) else none

/-- Mode 1 follows. Mode 2 sets AT_SYMLINK_NOFOLLOW here and O_NOFOLLOW
at the open. Both use the whole input name, relative to AT_FDCWD. -/
def lookup (m : Mem) (rd : ReadReplies) : Packet :=
  ⟨262, [atCwd, addr 51000, addr 54000, if m 50000 = 1 then 0 else 256], rd.entry.rc,
    if rd.entry.rc = 0 then .stat rd.entry.fields else .none⟩

def opening (m : Mem) (rd : ReadReplies) : Packet :=
  ⟨257, [atCwd, addr 51000, if m 50000 = 1 then 526592 else 657664], rd.openRead.rc, .none⟩

def descriptor (rd : ReadReplies) : Packet :=
  ⟨5, [rd.openRead.rc, addr 54000], rd.descriptor.rc,
    if rd.descriptor.rc = 0 then .stat rd.descriptor.fields else .none⟩

def probe (rd : ReadReplies) : Packet :=
  let n := rd.entry.fields.size + 1
  ⟨0, [rd.openRead.rc, addr 10000000, n], rd.input.rc, image 0 n rd.input.rc rd.input.words⟩

def release (rd : ReadReplies) : Packet := ⟨3, [rd.openRead.rc], rd.close.rc, .none⟩

/-- The two close sites implement one final operation after a successful
open. A rejected descriptor skips the probe but not the close. -/
def schedule (m : Mem) (rd : ReadReplies) : List Packet :=
  lookup m rd :: if accepted (input m) rd then
    opening m rd :: if rd.openRead.rc > 2147483647 then [] else
      descriptor rd :: (if checked rd then [probe rd] else []) ++ [release rd]
  else []

variable {e : Event} {op : Action} {es : List Event} {ops : List Action}
  {m : Mem} {a : Parts} {rd : ReadReplies} {wr : WriteReplies} {s : St}

theorem schedule_opened (accept : accepted (input m) rd = true) (fd : rd.openRead.rc ≤ 2147483647) :
    schedule m rd = [lookup m rd, opening m rd, descriptor rd] ++
      (if checked rd then [probe rd] else []) ++ [release rd] := by
  rw [schedule,ite_eq_left accept,ite_eq_right (Nat.not_lt.mpr fd),List.append_assoc]
  rfl

theorem schedule_reached (reach : reached (input m) rd = true) :
    schedule m rd = [lookup m rd, opening m rd, descriptor rd, probe rd, release rd] := by
  obtain ⟨accept,fd,check⟩ := reached_iff.mp reach
  rw [schedule_opened accept fd,ite_eq_left check]
  rfl

/-- Exactly one close iff the descriptor was acquired. This counts the
attempt, not an OS effect or even a zero return. -/
theorem closes (m : Mem) (rd : ReadReplies) :
    (schedule m rd).filter (fun p => p.number == 3) =
      if accepted (input m) rd ∧ rd.openRead.rc ≤ 2147483647 then [release rd] else [] := by
  by_cases accept : accepted (input m) rd = true
  · by_cases fd : rd.openRead.rc ≤ 2147483647
    · rw [ite_eq_left ⟨accept,fd⟩,schedule_opened accept fd]
      split <;> rfl
    · rw [schedule,ite_eq_left accept,ite_eq_left (Nat.lt_of_not_ge fd),
        ite_eq_right (fun h => fd h.2)]
      rfl
  · rw [schedule,ite_eq_right accept,ite_eq_right (fun h => accept h.1)]
    rfl

/-- Only the selected result words are needed for this observation. -/
theorem image_eq {nr n rc : Nat} {x y : Mem}
    (eq : ∀ i < LinuxSeed.hostWords, i ≠ 9987 → x i = y i) :
    image nr n rc x = image nr n rc y := by
  unfold image
  split
  · split
    · rename_i fit
      apply congrArg Image.buffer
      apply bytes_eq
      intro j hj
      exact eq _ (by unfold LinuxSeed.hostWords; omega) (by omega)
    · rfl
  · split
    · rw [fields,fields,eq 54000 (by decide) (by decide),eq 54001 (by decide) (by decide),
        eq 54003 (by decide) (by decide),eq 54006 (by decide) (by decide)]
    · rfl

private theorem sys_image (s : St) (r : Reply) :
    capture (call s.mem) r.rc (sys s r).after = capture (call s.mem) r.rc r.words := by
  apply congrArg (Packet.mk _ _ _)
  change image (s.mem 9980) (s.mem 9983) _ _ = image (s.mem 9980) (s.mem 9983) _ _
  unfold image
  split
  · rename_i nr
    split
    · rename_i fit
      apply congrArg Image.buffer
      apply bytes_eq
      intro i hi
      change (if 10000000+i = 9987 then r.rc else kernel (Isa.upd s.mem 9999 4) r _) = _
      rw [ite_eq_right (by omega),kernel,show Isa.upd s.mem 9999 4 9980 = s.mem 9980 from rfl,
        nr,ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left rfl,ite_eq_left (by omega)]
    · rfl
  · split
    · rename_i stat
      rw [fields,fields,sys_stat r stat.1 (i := 54000) (by decide) (by decide),
        sys_stat r stat.1 (i := 54001) (by decide) (by decide),
        sys_stat r stat.1 (i := 54003) (by decide) (by decide),
        sys_stat r stat.1 (i := 54006) (by decide) (by decide)]
    · rfl

private def project : Action → Option Packet
  | .meta site r => some (capture (LinuxMetadata.call (fun _ => 0) site) r.rc r.words)
  | .io site fd n r => some (capture (ioCall (fun _ => 0) fd n site) r.rc r.words)
  | _ => none

private theorem recorded (h : Recorded e op) : packet e = project op := by
  cases h with
  | pack | unpack => rfl
  | «meta» s r site args =>
    change some (capture (call s.mem) r.rc (sys s r).after) = _
    rw [sys_image,args]
    cases site with
    | rename _ mode => cases mode <;> rfl
    | _ => rfl
  | io s r site fd n args =>
    change some (capture (call s.mem) r.rc (sys s r).after) = _
    rw [sys_image,args]
    cases site <;> rfl

private theorem packets (h : Records es ops) : es.filterMap packet = ops.filterMap project := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp only [List.filterMap_cons,recorded head,ih]

private theorem input_actions (req : HostPath.request m = some a) (reading : m 50000 ≤ 2) :
    HostedFile.actions m rd wr = .pack 51000 (m 50001) (a.raw.length+1) 1 (a.raw ++ [0]) ::
      actions (input m) rd := by
  simp only [HostedFile.actions,req,Header.packs,Path.packs,ite_eq_left reading,
    List.cons_append,List.nil_append]

private theorem entry_project (m : Mem) (rd : ReadReplies) :
    project (.meta (.input (decide ((input m).regs R.mode = 1))) rd.entry) = some (lookup m rd) := by
  change project (.meta (.input (decide (m 50000 = 1))) rd.entry) = _
  simp only [project,LinuxMetadata.call,capture,used,image,lookup,decide_eq_true_eq,
    show ¬262 = 0 by decide,ite_false,or_true,true_and]
  rfl

private theorem open_project (m : Mem) (rd : ReadReplies) :
    project (.meta (.openRead (decide ((input m).regs R.mode = 1))) rd.openRead) =
      some (opening m rd) := by
  change project (.meta (.openRead (decide (m 50000 = 1))) rd.openRead) = _
  simp only [project,LinuxMetadata.call,decide_eq_true_eq]
  rfl

private theorem fd_project (rd : ReadReplies) :
    project (.meta (.descriptor rd.openRead.rc) rd.descriptor) = some (descriptor rd) := by
  simp only [project,LinuxMetadata.call,capture,used,image,descriptor,
    show ¬5 = 0 by decide,ite_false,true_or,true_and]
  rfl

theorem order (post : HostedFile.Post m rd wr s es) (req : HostPath.request m = some a)
    (reading : m 50000 ≤ 2) : es.filterMap packet = schedule m rd := by
  rw [packets post.records,input_actions req reading]
  have probe_eq : project (.io .input rd.openRead.rc rd.entry.fields.size rd.input) =
      some (probe rd) := rfl
  have close_eq : project (.io .close rd.openRead.rc rd.entry.fields.size rd.close) =
      some (release rd) := rfl
  simp only [actions,prefixActions,entryActions,openActions,ioActions,statActions,
    List.filterMap_append,apply_ite (List.filterMap project),List.filterMap_cons,
    List.filterMap_nil,entry_project,open_project,fd_project,probe_eq,close_eq,
    show ∀ dst src n w, project (.unpack dst src n w) = none from fun _ _ _ _ => rfl,
    show ∀ dst src n w bs, project (.pack dst src n w bs) = none from fun _ _ _ _ _ => rfl,
    ite_self,List.append_nil,List.nil_append,List.cons_append,schedule]
  split
  · split <;> rfl
  · rfl

theorem noMutation (post : HostedFile.Post m rd wr s es) (req : HostPath.request m = some a)
    (reading : m 50000 ≤ 2) : es.filterMap Journal.packet = [] := by
  rw [Journal.packets post.records,input_actions req reading]
  simp only [actions,prefixActions,entryActions,openActions,ioActions,statActions,
    List.filterMap_append,apply_ite (List.filterMap Journal.mutation),List.filterMap_cons,
    List.filterMap_nil,Journal.mutation,ite_self,List.nil_append]

end FormLang.Stage2.HostedFile.Read
