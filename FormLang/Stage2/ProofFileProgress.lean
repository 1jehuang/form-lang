import FormLang.Stage2.ProofFileOrigin

/-!
# Intermediate descriptor, stage and commit observations

Use the observed kernel return even when a write is short or fails. No
OS promise to synthesize any particular write result or to remove a
private stage after a failed attempt is made here.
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

/-- Value of the private entry after each operation under the single-stage
interpretation. The last effective mutation determines its contents. -/
def staged (f : Device) (old : Option Bytes) : Mutation → Option Bytes
  | .create _ rc => if rc ≤ 2147483647 then some [] else old
  | .write .. => some f.contents
  | .rename _ rc | .unlink _ rc => if rc = 0 then none else old

private theorem stage_fold (ms : List Mutation) :
    ms.foldl (update a wr f) d (stage a wr) = ms.foldl (staged f) (d (stage a wr)) := by
  induction ms generalizing d with
  | nil => rfl
  | cons op ms ih =>
    rw [List.foldl_cons,ih,List.foldl_cons]
    congr 1
    cases op <;> simp only [update,staged] <;> try split
    all_goals simp [put,distinct]

namespace Publication
variable (pub : Publication seed w x m rd wr t rs y a bs)
include pub

theorem stage_at (hp : List.IsPrefix xs (exchanges rs)) :
    (observe w d f xs).entries (stage a wr) =
      (xs.filterMap Exchange.change).foldl (staged f) (d (stage a wr)) := by
  obtain ⟨rest,cut⟩ := hp
  obtain ⟨before,after,rfl,rfl,_⟩ := List.filterMap_eq_append_iff.mp cut.symm
  have pre := List.prefix_append before after
  rw [pub.replay_at pre,replay,stage_fold,←pub.changes_at pre,List.filterMap_filterMap]
  rfl

/-- The fd refers to the private entry before the write, and the bytes
in the actual write buffer are the whole request even on error. -/
theorem write_at (pos : exchanges rs = xs ++ s :: ys) (nr : s.args.number = 1) :
    s.args.arg3 = bs.length ∧ span w s.input s.args.arg2 s.args.arg3 = bs ∧
    (observe w d f xs).binding = some (s.args.arg1,stage a wr) ∧
    (observe w d f (xs ++ [s])).entries (stage a wr) = some f.contents := by
  obtain ⟨l,row,u,cut,left,raw,_⟩ := row_at pos
  have hit : row ∈ rs := List.mem_iff_append.mpr ⟨_,_,cut⟩
  have change : row.change = some (.write s.args.arg1 s.args.arg3 s.rc) := by
    simp [Row.change,raw,Exchange.change,nr]
  have size := (pub.written (List.mem_filterMap.mpr ⟨_,hit,change⟩)).2.1
  obtain ⟨op,_,rec⟩ := pub.native.post.records.action (List.mem_map_of_mem hit)
  have words := (identify rec ((pub.event hit).1.symm.trans change)).words.write_args
  have ptr : s.args.arg2 = LinuxPort.addr 10000000 := by
    rw [Exchange.args,(pub.observed hit raw).args]; exact words.2.2.1
  have h : List.IsPrefix (l ++ [row]) rs := ⟨u,by simp [cut]⟩
  have sub := h.filterMap Row.step
  have step : row.step = some (.change (.write s.args.arg1 s.args.arg3 s.rc)) := by
    simp [Row.step,raw,Exchange.step,nr,Exchange.change]
  rw [pub.closes,List.filterMap_append,List.filterMap_cons,step,List.filterMap_nil] at sub
  refine ⟨size,by rw [size,ptr]; exact (pub.live_buffers hit raw).2.2.1,?_,?_⟩
  · rw [←left,observe_exchanges,localRun,pub.effects ((List.prefix_append ..).trans h)]
    exact local_write sub
  · have hp : List.IsPrefix (xs ++ [s]) (exchanges rs) := ⟨ys,by simp [pos]⟩
    rw [pub.stage_at hp,List.filterMap_append,List.foldl_append]
    simp [Exchange.change,nr,staged]

/-- Exactly five name/data/descriptor effects on success. The last
close's status may be nonzero. Sync and inspection calls are not effects. -/
theorem success_effects (ok : renamed (exchanges rs) = true) :
    let p := wr.opening.directory.rc
    let fd := wr.opening.create.rc
    (exchanges rs).filterMap (Exchange.effect w) =
      [.create p (stage a wr) 524482 384 fd, .write fd bs bs.length, .close fd 0,
       .rename p (stage a wr) p (target a) 0, .close p wr.clean.release.rc] := by
  obtain ⟨move,rc⟩ := (renamed_iff pub.schedule).mp ((pub.renamed_at (List.prefix_refl rs)).mp ok)
  have parts := move
  simp only [moving,Bool.and_eq_true,beq_iff_eq] at parts
  obtain ⟨⟨⟨start,done⟩,close⟩,_⟩ := parts
  have opened := (Bool.and_eq_true_iff.mp start).1
  have create := ((opened_iff_create _).mp opened).1
  have parent : wr.opening.directory.rc ≤ 2147483647 := by
    simp only [Write.opened,Write.named,Bool.and_eq_true,decide_eq_true_eq] at opened
    exact opened.1.1
  have count : wr.data.write.rc = bs.length := by
    simp only [Write.staged,Write.wrote,Bool.and_eq_true,decide_eq_true_eq] at done
    exact done.1.1.1.1
  have no : cleaning bs wr = false := by simp [cleaning,move,rc]
  rw [pub.script_effects]
  simp [closeScript,beforeClose,afterClose,create,start,opened,move,no,rc,parent,close,count,label]

end Publication

end FormLang.Stage2.HostedFile.Journal
