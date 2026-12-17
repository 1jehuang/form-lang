import FormLang.Stage2.ProofFileFlow
import FormLang.Stage2.HostedFileJournalReplay
import FormLang.Stage2.HostedFileJournalData

/-!
# Extract the publication journal from physical x86 registers

The actual RET, close attempts, raw mutations and even ignored failures are
on one run. Only after reading the register trace do we compare a result
word with a rename. No directory semantics or successful transfer is used.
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

structure Publication (seed : Bytes) (w : Window) (x : State) (m : Mem) (rd : ReadReplies)
    (wr : WriteReplies) (t : St) (rs : List Row) (y : State) (a : Parts) (bs : Bytes) : Prop where
  native : Native seed w x m rd wr t (rs.map Row.event) y
  prepare : HostPath.prepare m = some (a,bs)
  mode : m 50000 = 3
  flow : ∃ pc, address seed 20 = some (imageBase+pc) ∧ Flow seed w [] pc x returnIP y rs

theorem capture (run : Native seed w x m rd wr t es y) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) :
    ∃ rs, rs.map Row.event = es ∧ Publication seed w x m rd wr t rs y a bs := by
  obtain ⟨_,slot,path⟩ := run.implemented
  obtain ⟨_,rfl,flow⟩ := sample_all path
  exact ⟨_,rfl,run,prep,mode,_,slot,flow⟩

theorem Row.split (pos : rs.map Row.event = pre ++ e :: tail) :
    ∃ before row after, rs = before ++ row :: after ∧ before.map Row.event = pre ∧
      row.event = e ∧ after.map Row.event = tail := by
  obtain ⟨_,_,rfl,l,rest⟩ := List.map_eq_append_iff.mp pos
  obtain ⟨_,_,rfl,eq,r⟩ := List.map_eq_cons_iff.mp rest
  exact ⟨_,_,_,rfl,l,eq,r⟩

namespace Publication
variable (pub : Publication seed w x m rd wr t rs y a bs)
include pub

theorem cap : bs.length ≤ 8388608 := by
  rw [(prepared pub.prepare).2.2]; exact (HostPath.prepare_exact.mp pub.prepare).header.2.2.1

theorem sample (hit : row ∈ rs) : ∃ ip u exit v, Sample seed w row ip u exit v := by
  obtain ⟨_,_,flow⟩ := pub.flow
  obtain ⟨_,_,rfl⟩ := List.mem_iff_append.mp hit
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := flow.cut
  exact ⟨_,_,_,_,h⟩

theorem observed (hit : row ∈ rs) (raw : row.syscall = some s) : Observed w row.event s := by
  obtain ⟨_,_,_,_,one⟩ := pub.sample hit
  exact one.observed raw

theorem syscall (hit : row ∈ rs) (cmd : row.event.command = 4) :
    ∃ s, row.syscall = some s ∧ Observed w row.event s := by
  obtain ⟨_,_,_,_,one⟩ := pub.sample hit
  obtain ⟨_,eq⟩ := one.raw_iff.mp cmd
  exact ⟨_,eq,one.observed eq⟩

theorem event (hit : row ∈ rs) :
    row.change = packet row.event ∧ row.step = closeStep row.event := by
  obtain ⟨_,_,_,_,one⟩ := pub.sample hit
  exact one.eq

theorem schedule : (rs.map Row.event).filterMap packet = script bs wr :=
  (packets pub.native.post.records).trans (script_eq pub.prepare pub.mode)

theorem changes : rs.filterMap Row.change = script bs wr := by
  obtain ⟨_,_,flow⟩ := pub.flow
  exact flow.projections.1.trans pub.schedule

theorem closes : rs.filterMap Row.step = closeScript bs wr := by
  obtain ⟨_,_,flow⟩ := pub.flow
  exact flow.projections.2.trans (closeScript_eq pub.native.post pub.prepare pub.mode)

theorem pass : t.mem 50005 = 1 ↔ ∃ p, Mutation.rename p 0 ∈ rs.filterMap Row.change := by
  rw [pub.native.post.write_pass pub.prepare,pub.mode,admit,pub.changes,←pub.schedule]
  exact (renamed_iff pub.schedule).symm

/-- The pre-store RAX, not a caller report, decides publication. -/
theorem committed : (view w y).mem 50005 = 1 ↔
    ∃ row ∈ rs, ∃ s, row.syscall = some s ∧ s.change = some (.rename wr.opening.directory.rc 0) := by
  rw [show (view w y).mem 50005 = t.mem 50005 from pub.native.pass,pub.pass]
  constructor
  · rintro ⟨p,hit⟩
    have mem := hit
    rw [pub.changes,←pub.schedule] at mem
    cases ((rename_mem_iff pub.schedule).mp mem).2.1
    obtain ⟨row,hr,h⟩ := List.mem_filterMap.mp hit
    rw [Row.change] at h
    obtain ⟨s,raw,change⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_,hr,s,raw,change⟩
  · rintro ⟨row,hr,s,eq,change⟩
    exact ⟨_,List.mem_filterMap.mpr ⟨_,hr,by rw [Row.change,eq,Option.bind_some,change]⟩⟩

theorem mutation_at {change : Mutation} (pos : rs = before ++ row :: after)
    (hit : row.change = some change) :
    ∃ left op right s, HostedFile.actions m rd wr = left ++ op :: right ∧
      Records (before.map Row.event) left ∧ Identified row.event op change ∧
      Records (after.map Row.event) right ∧ row.syscall = some s ∧ s.change = some change ∧
      Observed w row.event s ∧ Buffers w row.event s.input a bs wr := by
  have occurs : row ∈ rs := List.mem_iff_append.mpr ⟨_,_,pos⟩
  have loc : rs.map Row.event = before.map Row.event ++ row.event :: after.map Row.event := by
    rw [pos,List.map_append,List.map_cons]
  obtain ⟨l,op,r,eq,pre,one,post,_⟩ := packet_split pub.native.post.records loc
    ((pub.event occurs).1.symm.trans hit)
  obtain ⟨s,raw,o⟩ := pub.syscall occurs one.command
  rw [Row.change,raw,Option.bind_some] at hit
  exact ⟨l,op,r,s,eq,pre,one,post,raw,hit,o,
    o.buffers pub.native.post (List.mem_map_of_mem occurs) pub.prepare⟩

end Publication

end FormLang.Stage2.HostedFile.Journal
