import FormLang.Stage2.ProofFileNames
import FormLang.Stage2.HostedFileJournalStat

/-!
# Storage conditions on raw kernel transitions, not guest replies

These are the byte and length assumptions on the one observed staging
inode. They are scoped to calls present in the register stream. In
particular no comparison, cleared word, successful operation, status, or
equality of the on-disk and intended contents is assumed. The directory
interpretation still requires synchronous local namespace operations,
pinned descriptor bindings, and no interfering writers or unlinks.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPort (Event)
open HostPath (Parts key)
open HostFile (Directory)
open Install (Device)
open HostPort (Window view)
open LinuxExec (State returnIP)
open LinuxSeed (hostWords address imageBase)
open ProofGate.FileSlot (service impl Native Body)
variable {seed bs : Bytes} {w : Window} {x y z : State} {pc dst site exit n : Nat}
  {a : Parts} {d : Directory} {f : Device} {m : Mem} {rd : ReadReplies} {wr : WriteReplies}
  {t : St} {es hist pre tail : List Event} {e : Event}
variable {row : Row} {rs before after : List Row} {s : Exchange}

abbrev exchanges (rs : List Row) := rs.filterMap Row.syscall

/-- The post-kernel stat buffer in the caller's mapped physical RAM. -/
def Exchange.stat (w : Window) (x : Exchange) : LinuxMetadata.Fields :=
  let m := (view w x.reply).mem
  ⟨(m 54000,m 54001),m 54003 % 2^32,m 54006⟩

/-- No access to the file-service status, action list, write-reply record,
source program, or proposed destination is needed to state these conditions. -/
structure Storage (w : Window) (d : Directory) (f : Device) (xs : List Exchange) : Prop where
  exclusive : ∀ s ∈ xs, s.args.number = 257 → s.args.arg3 = 524482 → s.rc ≤ 2147483647 →
    d (nameAt w s.input s.args.arg2) = none
  write : ∀ s ∈ xs, s.args.number = 1 → s.rc = LinuxFile.returned f.writeError f.written
  after : ∀ pre s tail, xs = pre ++ s :: tail → (∃ old ∈ pre, old.args.number = 1) →
    s.args.number = 5 → s.args.arg2 = LinuxPort.addr 54000 →
    LinuxMetadata.regular s.rc (s.stat w) = true → f.contents.length = (s.stat w).size
  read : ∀ s ∈ xs, s.args.number = 17 → s.args.arg2 = LinuxPort.addr 12000000 → s.args.arg4 = 0 →
    s.rc = LinuxFile.returned f.readError (f.probe s.args.arg3).length ∧
    (f.readError = none → Copied w s.input s.reply s.args.arg3 (f.probe s.args.arg3))

theorem exchange_at (pos : rs = before ++ row :: after) (raw : row.syscall = some s) :
    exchanges rs = exchanges before ++ s :: exchanges after := by
  simp only [exchanges,pos,List.filterMap_append,List.filterMap_cons,raw]

theorem exchange_mem (hit : row ∈ rs) (raw : row.syscall = some s) : s ∈ exchanges rs :=
  List.mem_filterMap.mpr ⟨_,hit,raw⟩

theorem PacketWords.create_args {p fd : Nat} {op : Action} (h : PacketWords e op (.create p fd)) :
    e.before 9980 = 257 ∧ e.before 9981 = p ∧ e.before 9982 = LinuxPort.addr 53000 ∧
    e.before 9983 = 524482 ∧ e.before 9984 = 384 ∧ e.after 9987 = fd := by
  cases h with
  | create nr dir ptr flags mode rc => exact ⟨nr,dir,ptr,flags,mode,rc⟩

theorem PacketWords.write_args {fd size rc : Nat} {op : Action} (h : PacketWords e op (.write fd size rc)) :
    e.before 9980 = 1 ∧ e.before 9981 = fd ∧ e.before 9982 = LinuxPort.addr 10000000 ∧
    e.before 9983 = size ∧ e.after 9987 = rc := by
  cases h with
  | write nr handle ptr len ret => exact ⟨nr,handle,ptr,len,ret⟩

namespace Publication
variable (pub : Publication seed w x m rd wr t rs y a bs)
include pub

theorem stage_fresh (os : Storage w d f (exchanges rs)) (opened : Write.opened 3 wr.opening = true) :
    d (stage a wr) = none := by
  obtain ⟨tried,fd⟩ := (opened_iff_create _).mp opened
  have create : Mutation.create wr.opening.directory.rc wr.opening.create.rc ∈
      rs.filterMap Row.change := by rw [pub.changes]; simp [script,tried]
  obtain ⟨row,hit,action⟩ := List.mem_filterMap.mp create
  obtain ⟨_,_,pos⟩ := List.mem_iff_append.mp hit
  obtain ⟨_,_,_,s,_,_,id,_,raw,_,live,_⟩ := pub.mutation_at pos action
  have name := (pub.live_buffers hit raw).2.2.2
  have close := os.exclusive s (exchange_mem hit raw)
  rw [Exchange.args,live.args,Exchange.rc,live.reply_rax] at close
  obtain ⟨nr,_,ptr,flags,_,rc⟩ := id.words.create_args
  have useName : Write.UsesStage row.event := ⟨ptr,.inl nr⟩
  rw [← name useName,←ptr]
  exact close nr flags (rc.symm ▸ fd)

theorem write_return (os : Storage w d f (exchanges rs)) (start : Write.started 3 wr.opening = true) :
    wr.data.write.rc = LinuxFile.returned f.writeError f.written := by
  have write : Mutation.write wr.opening.create.rc bs.length wr.data.write.rc ∈
      rs.filterMap Row.change := by rw [pub.changes]; simp [script,start]
  obtain ⟨row,hit,action⟩ := List.mem_filterMap.mp write
  obtain ⟨_,_,pos⟩ := List.mem_iff_append.mp hit
  obtain ⟨_,_,_,s,_,_,id,_,raw,_,live,_⟩ := pub.mutation_at pos action
  have actual := os.write s (exchange_mem hit raw)
  rw [Exchange.args,live.args,Exchange.rc,live.reply_rax] at actual
  obtain ⟨nr,_,_,_,rc⟩ := id.words.write_args
  exact rc.symm.trans (actual nr)

private theorem past_write (layout : rs = before ++ row :: after)
    (old : ∃ e ∈ before.map Row.event, e.command = 4 ∧ e.before 9980 = 1) :
    ∃ s ∈ exchanges before, s.args.number = 1 := by
  obtain ⟨_,hit,cmd,nr⟩ := old
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
  have all : r ∈ rs := layout.symm ▸ List.mem_append_left _ mem
  obtain ⟨s,raw,o⟩ := pub.syscall all cmd
  exact ⟨s,exchange_mem mem raw,by rw [Exchange.args,o.args]; exact nr⟩

theorem write_size (os : Storage w d f (exchanges rs)) (start : Write.started 3 wr.opening = true)
    (wrote : Write.wrote bs wr.data = true) (reg : wr.data.after.regular = true) :
    f.contents.length = wr.data.after.fields.size := by
  obtain ⟨_,_,_,pos,cmd,nr,_,ptr,rc,words,earlier⟩ := after_stat pub.native.post pub.prepare pub.mode start wrote
  obtain ⟨before,_,_,s,layout,rfl,_,_,raw,live⟩ := pub.entry_at pos cmd
  have after := os.after _ s _ (exchange_at layout raw) (pub.past_write layout earlier)
  have buf (i : Nat) (hi : i < 18) :
      (view w s.reply).mem (54000+i) = wr.data.after.words (54000+i) :=
    (live.response _ (by unfold hostWords; omega) (by omega)).trans (words i hi)
  have fields : s.stat w = wr.data.after.fields := by
    unfold Exchange.stat Reply.fields
    dsimp only
    erw [buf 0 (by decide),buf 1 (by decide),buf 3 (by decide),buf 6 (by decide)]
  rw [Exchange.args,live.args,Exchange.rc,live.reply_rax,rc,fields] at after
  exact after nr ptr reg

/-- The input endpoint comes from the program's own earlier clear. Only
copied bytes and the untouched suffix are specified at the kernel edge. -/
theorem readback (os : Storage w d f (exchanges rs)) (reached : probing bs wr = true) :
    Install.Pread bs.length wr.data.pread f := by
  obtain ⟨_,e,_,pos,cmd,nr⟩ := (probing_iff pub.native.post pub.prepare pub.mode).mp reached
  obtain ⟨_,ptr,len,offset,rc,buf⟩ := pread_at pub.native.post pub.prepare pub.mode pos cmd nr
  obtain ⟨_,row,_,s,eq,_,_,_,raw,live⟩ := pub.entry_at pos cmd
  have seen := exchange_mem (List.mem_iff_append.mpr ⟨_,_,eq⟩) raw
  have probe := os.read s seen
  rw [Exchange.args,live.args,Exchange.rc,live.reply_rax,rc] at probe
  obtain ⟨count,data⟩ := probe nr ptr offset
  change e.before 9983 = bs.length at len
  dsimp only [call] at count data
  rw [len] at count data
  refine ⟨count,fun no => ⟨(view w s.input).mem,?_,?_⟩⟩
  · have occurs := List.mem_iff_append.mpr ⟨_,_,pos⟩
    rw [live.ram _ (by have := pub.cap; unfold hostWords; omega)]
    exact (pub.native.post.written a bs pub.prepare e occurs cmd).cleared nr
  intro i hi
  have size : (f.probe bs.length).length ≤ bs.length := by
    simp only [Device.probe,List.length_take]; omega
  exact (buf i hi).symm.trans ((live.response _
    (by have := pub.cap; unfold hostWords; omega) (by omega)).symm.trans
      ((data no).words size pub.cap i hi))

/-- Derive the full abstract OS premise of the earlier receipt proof.
That premise only needs the private-name collision check once writing
starts. The live observation also covers the earlier fstat failure. -/
theorem storage (os : Storage w d f (exchanges rs)) : Install.OS d a bs wr f := by
  intro start
  refine ⟨pub.stage_fresh os (Bool.and_eq_true_iff.mp start).1,pub.write_return os start,?_,?_⟩
  · intro written mode sync reg
    exact pub.write_size os start (decide_eq_true ⟨written,mode,sync⟩) reg
  intro written mode sync reg id size perm
  apply pub.readback os
  simp only [probing,Write.wrote,Write.checked,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨start,written,mode,sync⟩,reg,id,size,perm⟩

end Publication

end FormLang.Stage2.HostedFile.Journal
