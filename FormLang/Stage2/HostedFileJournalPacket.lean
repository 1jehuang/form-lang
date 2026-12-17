import FormLang.Stage2.HostedFileJournal

/-! Identify journal entries in the recorded slot-20 dialogue. This checks
the argument words and raw return, not the OS interpretation of a pointer,
descriptor, or result. Unused trailing words are not assumed to be zero. -/
namespace FormLang.Stage2.HostedFile.Journal
open HostPort (Event)
open LinuxPort (Call addr)

variable {e : Event} {op : Action} {x : Mutation} {es : List Event} {ops : List Action}

/-- The command and argument bank distinguish the staging open from the
other openat sites. Transfers do not inspect stale syscall arguments. -/
theorem recorded (h : Recorded e op) : packet e = mutation op := by
  cases h with
  | pack | unpack => rfl
  | «meta» s r site args =>
    have nr : (sys s r).before 9980 = (LinuxMetadata.call s.mem site).number :=
      congrArg Call.number args
    have parent : (sys s r).before 9981 = (LinuxMetadata.call s.mem site).arg1 :=
      congrArg Call.arg1 args
    have name : (sys s r).before 9982 = (LinuxMetadata.call s.mem site).arg2 :=
      congrArg Call.arg2 args
    simp only [packet,nr,parent,name]
    cases site with
    | rename _ mode => cases mode <;> rfl
    | _ => rfl
  | io s r site fd size args =>
    have nr : (sys s r).before 9980 = (ioCall s.mem fd size site).number :=
      congrArg Call.number args
    have file : (sys s r).before 9981 = (ioCall s.mem fd size site).arg1 :=
      congrArg Call.arg1 args
    have count : (sys s r).before 9983 = (ioCall s.mem fd size site).arg3 :=
      congrArg Call.arg3 args
    simp only [packet,nr,file,count]
    cases site <;> rfl

theorem packets (h : Records es ops) : es.filterMap packet = ops.filterMap mutation := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp only [List.filterMap_cons,recorded head,ih]

/-- Every used syscall word, indexed by the actual action and projected
mutation. Only renameat2 uses 9985. Regular and executable publication both
use renameat, but their recorded actions still distinguish the two modes. -/
inductive PacketWords (e : Event) : Action → Mutation → Prop where
  | create {p : Nat} {r : Reply} (nr : e.before 9980 = 257) (parent : e.before 9981 = p)
      (stage : e.before 9982 = addr 53000) (flags : e.before 9983 = 524482)
      (mode : e.before 9984 = 384) (rc : e.after 9987 = r.rc) :
      PacketWords e (.meta (.create p) r) (.create p r.rc)
  | write {fd size : Nat} {r : Reply} (nr : e.before 9980 = 1) (file : e.before 9981 = fd)
      (data : e.before 9982 = addr 10000000) (count : e.before 9983 = size)
      (rc : e.after 9987 = r.rc) : PacketWords e (.io .write fd size r) (.write fd size r.rc)
  | unlink {p : Nat} {r : Reply} (nr : e.before 9980 = 263) (parent : e.before 9981 = p)
      (stage : e.before 9982 = addr 53000) (flags : e.before 9983 = 0)
      (rc : e.after 9987 = r.rc) : PacketWords e (.meta (.unlink p) r) (.unlink p r.rc)
  | rename {p : Nat} {mode : HostFile.Mode} {r : Reply}
      (nr : e.before 9980 = if mode = .exclusive then 316 else 264)
      (srcParent : e.before 9981 = p) (stage : e.before 9982 = addr 53000)
      (dstParent : e.before 9983 = p) (target : e.before 9984 = addr 52000)
      (noReplace : mode = .exclusive → e.before 9985 = 1) (rc : e.after 9987 = r.rc) :
      PacketWords e (.meta (.rename p mode) r) (.rename p r.rc)

structure Identified (e : Event) (op : Action) (x : Mutation) : Prop where
  record : Recorded e op
  selected : mutation op = some x
  command : e.command = 4
  port : e.before 9999 = 4
  words : PacketWords e op x

theorem Identified.packet (h : Identified e op x) : packet e = some x :=
  (recorded h.record).trans h.selected

theorem identify (h : Recorded e op) (hit : packet e = some x) : Identified e op x := by
  rw [recorded h] at hit
  cases h with
  | pack | unpack => cases hit
  | «meta» s r site args =>
    refine ⟨.meta s r site args,hit,rfl,rfl,?_⟩
    cases site with
    | create p =>
      cases Option.some.inj hit
      obtain ⟨nr,parent,name,flags,mode,_⟩ := Call.mk.inj args
      exact .create nr parent name flags mode rfl
    | unlink p =>
      cases Option.some.inj hit
      obtain ⟨nr,parent,name,flags,_⟩ := Call.mk.inj args
      exact .unlink nr parent name flags rfl
    | rename p mode =>
      cases Option.some.inj hit
      cases mode <;>
        obtain ⟨nr,src,old,dst,new,flag,_⟩ := Call.mk.inj args <;>
        exact .rename nr src old dst new (by intro eq; cases eq <;> exact flag) rfl
    | _ => cases hit
  | io s r site fd size args =>
    refine ⟨.io s r site fd size args,hit,rfl,rfl,?_⟩
    cases site with
    | write =>
      cases Option.some.inj hit
      obtain ⟨nr,file,data,count,_⟩ := Call.mk.inj args
      exact .write nr file data count rfl
    | _ => cases hit

variable {pre post : List Event}

/-- Split at this occurrence, even if an identical event also occurs earlier. -/
theorem recorded_split (h : Records (pre ++ e :: post) ops) :
    ∃ before op after, ops = before ++ op :: after ∧
      Records pre before ∧ Recorded e op ∧ Records post after := by
  induction pre generalizing ops with
  | nil =>
    cases h with
    | cons head tail => exact ⟨[],_,_,rfl,.nil,head,tail⟩
  | cons _ _ ih =>
    cases h with
    | cons head tail =>
      obtain ⟨before,op,after,rfl,left,one,right⟩ := ih tail
      exact ⟨_ :: before,op,after,rfl,.cons head left,one,right⟩

/-- The two unfiltered histories stay aligned on both sides of the selected
packet. Applying `packets` to either side also recovers its journal slice. -/
theorem packet_split (h : Records es ops) (pos : es = pre ++ e :: post)
    (hit : packet e = some x) :
    ∃ before op after, ops = before ++ op :: after ∧
      Records pre before ∧ Identified e op x ∧ Records post after ∧
      pre.length = before.length ∧ post.length = after.length := by
  subst es
  obtain ⟨before,op,after,split,left,one,right⟩ := recorded_split h
  exact ⟨before,op,after,split,left,identify one hit,right,left.length,right.length⟩

end FormLang.Stage2.HostedFile.Journal
