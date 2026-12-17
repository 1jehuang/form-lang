import FormLang.Stage2.ProofFileReplay

/-!
# Path binding at openat in the raw publication trace

Every attempted create is the fourth syscall. Relate the actual names at
openat and newfstatat to the target and to the bytes just returned by
getrandom. No filename freshness or randomness follows from this fact.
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


variable {xs ys : List Exchange}

/-- Split a particular occurrence. This is stronger than selecting an
arbitrary event with the same register values. -/
theorem row_at (pos : exchanges rs = xs ++ s :: ys) :
    ∃ before row after, rs = before ++ row :: after ∧ exchanges before = xs ∧
      row.syscall = some s ∧ exchanges after = ys := by
  obtain ⟨l,r,rfl,left,right⟩ := List.filterMap_eq_append_iff.mp pos
  obtain ⟨skip,row,tail,rfl,hidden,raw,rest⟩ := List.filterMap_eq_cons_iff.mp right
  exact ⟨l ++ skip,row,tail,(List.append_assoc ..).symm,by
    rw [exchanges,List.filterMap_append,left,List.filterMap_eq_nil_iff.mpr hidden,List.append_nil],raw,rest⟩

private def syscalls (es : List Event) := es.filter (fun e => e.command == 4)

private structure Live (w : Window) (a : Parts) (e : Event) (s : Exchange) : Prop where
  observed : Observed w e s
  parent : nameAt w s.input (LinuxPort.addr 51000) = key a.parent
  dest : nameAt w s.input (LinuxPort.addr 52000) = target a

private inductive Aligned (w : Window) (a : Parts) : List Event → List Exchange → Prop where
  | nil : Aligned w a [] []
  | cons {e : Event} {es : List Event} {s : Exchange} {xs : List Exchange} (head : Live w a e s) (tail : Aligned w a es xs) : Aligned w a (e::es) (s::xs)

namespace Publication
variable (pub : Publication seed w x m rd wr t rs y a bs)
include pub

private theorem aligned (sub : before ⊆ rs) : Aligned w a (syscalls (before.map Row.event)) (exchanges before) := by
  induction before with
  | nil => exact .nil
  | cons r l ih =>
    have mem : r ∈ rs := sub List.mem_cons_self
    have tail := ih (fun _ hit => sub (List.mem_cons_of_mem _ hit))
    cases raw : r.syscall with
    | none =>
      have nr : r.event.command ≠ 4 := fun cmd => by
        obtain ⟨_,h,_⟩ := pub.syscall mem cmd
        rw [raw] at h
        contradiction
      simpa only [syscalls,List.map_cons,List.filter_cons,beq_iff_eq,nr,ite_false,
        exchanges,List.filterMap_cons,raw] using tail
    | some s =>
      have obs := pub.observed mem raw
      obtain ⟨parent,dest,_⟩ := pub.live_buffers mem raw
      simpa only [syscalls,List.map_cons,List.filter_cons,beq_iff_eq,obs.command,ite_true,
        exchanges,List.filterMap_cons,raw] using Aligned.cons (Live.mk obs parent dest) tail

omit pub in
private theorem skip_packs {l : List Event} (packs : ∀ e ∈ l, e.command = 5) : syscalls l = [] :=
  List.filter_eq_nil_iff.mpr (fun e h => by simp [packs e h])

omit pub in
private theorem names {p gap : List Event} {dir prior rnd unpack pack : Event}
    (h : NamingAt wr.opening p dir prior gap rnd)
    (st : StageNameAt a wr.opening rnd unpack pack e) :
    syscalls (p ++ dir :: prior :: (gap ++ [rnd,unpack,pack])) = [dir,prior,rnd] := by
  have empty : syscalls gap = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hit
    obtain ⟨op,inside,one⟩ := h.decode.action hit
    split at inside
    · cases List.mem_singleton.mp inside
      cases one
      exact (by decide : ¬ (6 == 4) = true)
    · contradiction
  obtain ⟨un,_,_,_,_,pa,_⟩ := st.transfers
  have ep := skip_packs h.packs
  unfold syscalls at *
  simp only [List.filter_append,ep,empty,List.nil_append,List.filter_cons,h.directory.command,
    h.target.command,h.random.command,pa,un]
  rfl

private theorem create_prefix {p fd : Nat} (pos : rs = before ++ row :: after)
    (h : row.change = some (.create p fd)) :
    ∃ dir prior rnd unpack pack d q r pre gap,
      exchanges before = [d,q,r] ∧ Live w a dir d ∧ Live w a prior q ∧ Live w a rnd r ∧
      NamingAt wr.opening pre dir prior gap rnd ∧ StageNameAt a wr.opening rnd unpack pack row.event ∧
      dir.after 9987 = p ∧ row.event.after 9987 = fd := by
  have hit : row ∈ rs := List.mem_iff_append.mpr ⟨_,_,pos⟩
  have loc : rs.map Row.event = before.map Row.event ++ row.event :: after.map Row.event := by
    rw [pos,List.map_append,List.map_cons]
  obtain ⟨pre,dir,prior,gap,rnd,unpack,pack,layout,naming,stage,par,got⟩ :=
    random_before_create pub.native.post pub.prepare pub.mode loc ((pub.event hit).1.symm.trans h)
  have live := pub.aligned (before := before) (by rw [pos]; exact List.subset_append_left ..)
  rw [layout,names naming stage] at live
  generalize exchanges before = xs at live
  cases live with
  | cons first rest => cases rest with
    | cons second rest => cases rest with
      | cons third rest =>
        cases rest
        exact ⟨_,_,_,_,_,_,_,_,_,_,rfl,first,second,third,naming,stage,par,got⟩

/-- A full raw getrandom reply feeds the sibling. The lookup names the
requested destination, never follows the final component, and must have
seen absence or a regular mode. Only the descriptor guard, not an inode
identity or a real OS lookup, is derived here. -/
structure OpenedAt (w : Window) (a : Parts) (d q r s : Exchange) : Prop where
  directory : d.args.number = 257 ∧ d.args.arg1 = LinuxMetadata.atCwd ∧
    d.args.arg3 = 589824 ∧ nameAt w d.input d.args.arg2 = key a.parent ∧ d.rc ≤ 2147483647
  lookup : q.args.number = 262 ∧ q.args.arg1 = d.rc ∧ nameAt w q.input q.args.arg2 = target a ∧
    q.args.arg3 = LinuxPort.addr 54000 ∧ q.args.arg4 = 256
  guard : q.rc = Stat.enoent ∨ (q.rc = 0 ∧
    32768 ≤ (view w q.reply).mem 54003 % 2^32 ∧ (view w q.reply).mem 54003 % 2^32 < 36864)
  random : r.args.number = 318 ∧ r.args.arg1 = LinuxPort.addr 55000 ∧ r.args.arg2 = 16 ∧
    r.args.arg3 = 0 ∧ r.rc = 16
  create : s.args.number = 257 ∧ s.args.arg1 = d.rc ∧ s.args.arg3 = 524482 ∧ s.args.arg4 = 384
  name : let seed := span w r.reply r.args.arg1 16
    let suffix := HostPath.hex seed
    nameAt w s.input s.args.arg2 = HostFile.sibling (target a) (key suffix) ∧
      suffix.length = 32 ∧ (∀ b ∈ suffix, HostPath.LowerHex b) ∧ HostPath.unhex suffix = seed

theorem create_origin (pos : exchanges rs = xs ++ s :: ys)
    (nr : s.args.number = 257) (flags : s.args.arg3 = 524482) :
    ∃ d q r, xs = [d,q,r] ∧ OpenedAt w a d q r s ∧ nameAt w s.input s.args.arg2 = stage a wr := by
  obtain ⟨l,row,u,cut,left,raw,_⟩ := row_at pos
  have hit : row ∈ rs := List.mem_iff_append.mpr ⟨_,_,cut⟩
  have obs := pub.observed hit raw
  have num : row.event.before 9980 = 257 := by rw [Exchange.args,obs.args] at nr; exact nr
  have ptr : row.event.before 9982 = LinuxPort.addr 53000 := by
    rcases open_at pub.native.post pub.prepare pub.mode (List.mem_map_of_mem hit) obs.command num with bad | ok
    · rw [Exchange.args,obs.args] at flags
      exact False.elim ((by decide : (589824:Nat) ≠ 524482) (bad.2.symm.trans flags))
    exact ok.1
  have change : row.change = some (.create s.args.arg1 s.rc) := by
    simp [Row.change,raw,Exchange.change,Exchange.args,obs.args,call,num,ptr]
  obtain ⟨dir,prior,rnd,_,_,d,q,r,_,_,eq,hd,hq,hr,n,st,parent,_⟩ := pub.create_prefix cut change
  have name : nameAt w s.input s.args.arg2 = stage a wr := by
    rw [Exchange.args,obs.args,call,ptr]
    exact (pub.live_buffers hit raw).2.2.2 ⟨ptr,.inl num⟩
  have rand : span w r.reply r.args.arg1 16 = bytes rnd.after 55000 16 := by
    rw [Exchange.args,hr.observed.args,call,n.random.pointer,span_eq (by decide)]
    exact bytes_eq fun i hi => hr.observed.response _ (by unfold hostWords; omega) (by omega)
  refine ⟨d,q,r,left.symm.trans eq,⟨?_,?_,?_,?_,?_,?_⟩,name⟩
  · rw [Exchange.args,hd.observed.args,Exchange.rc,hd.observed.reply_rax]
    exact ⟨n.directory.number,n.directory.cwd,n.directory.flags,
      by rw [call,n.directory.pointer]; exact hd.parent,n.bound⟩
  · rw [Exchange.args,hq.observed.args,Exchange.rc,hd.observed.reply_rax]
    exact ⟨n.target.number,n.target.parent,by rw [call,n.target.pointer]; exact hq.dest,
      n.target.buffer,n.target.flags⟩
  · rw [Exchange.rc,hq.observed.reply_rax,hq.observed.response 54003 (by decide) (by decide)]
    exact n.guard
  · rw [Exchange.args,hr.observed.args,Exchange.rc,hr.observed.reply_rax]
    exact ⟨n.random.number,n.random.pointer,n.random.count,n.random.flags,st.full⟩
  · exact ⟨nr,parent.symm.trans hd.observed.reply_rax.symm,flags,
      by rw [Exchange.args,obs.args]; exact st.create.permissions⟩
  · dsimp only
    rw [name,rand]
    exact st.suffix

end Publication

end FormLang.Stage2.HostedFile.Journal
