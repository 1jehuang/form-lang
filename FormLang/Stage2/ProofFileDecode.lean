import FormLang.Stage2.ProofFileObservation
import FormLang.Stage2.ProofFileLocal
import FormLang.Stage2.HostedFileJournalRoles

/-!
# From raw syscall arguments to actual mode-3 effects

The decoder reads the flags (not the stage pointer) to select a create.
Recover the names, both directory descriptors, payload and all close
attempts, in order, from this single run. No storage contract is needed.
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

namespace Publication
variable (pub : Publication seed w x m rd wr t rs y a bs)
include pub

private theorem changed {c : Mutation} (hit : row ∈ rs) (raw : row.syscall = some s)
    (found : s.change = some c) :
    s.effect w = some (label a wr bs (.change c)) := by
  have obs := pub.observed hit raw
  have mem : row.event ∈ rs.map Row.event := List.mem_map_of_mem hit
  have select : row.change = some c := by rw [Row.change, raw, Option.bind_some, found]
  have known := List.mem_filterMap.mpr ⟨_,hit,select⟩
  obtain ⟨_,_,rec⟩ := pub.native.post.records.action mem
  have words := (identify rec ((pub.event hit).1.symm.trans select)).words
  obtain ⟨_,dest,data,name⟩ := pub.live_buffers hit raw
  rw [Exchange.effect,Exchange.args,obs.args,Exchange.rc,obs.reply_rax]
  dsimp only [call]
  cases words with
  | create nr p ptr flags mode rc =>
    have stageName := name ⟨ptr,.inl nr⟩
    simp [nr,p,ptr,flags,mode,rc,label,stageName]
  | write nr fd ptr count rc =>
    have size := (pub.written known).2.1
    simp [nr,fd,ptr,count,rc,label,size,data]
  | unlink nr p ptr flags rc =>
    have stageName := name ⟨ptr,.inr (.inr (.inl nr))⟩
    simp [nr,p,ptr,flags,rc,label,stageName]
  | rename nr p ptr q dst _ rc =>
    have yes : row.event.before 9980 = 264 := by
      split at nr
      · exact (no_exclusive pub.native.post pub.prepare pub.mode mem obs.command nr).elim
      · exact nr
    have stageName := name ⟨ptr,.inr (.inr (.inr (.inl yes)))⟩
    simp [yes,p,ptr,q,dst,rc,label,dest,stageName]

private theorem unchanged (hit : row ∈ rs) (raw : row.syscall = some s)
    (none : s.change = Option.none) (notClose : s.args.number ≠ 3) : s.effect w = Option.none := by
  have obs := pub.observed hit raw
  by_cases openCall : s.args.number = 257
  · have nr : row.event.before 9980 = 257 := by
      rw [Exchange.args,obs.args] at openCall
      exact openCall
    rcases open_at pub.native.post pub.prepare pub.mode (List.mem_map_of_mem hit) obs.command nr with
      ⟨_,flags⟩ | ⟨ptr,_⟩
    · rw [Exchange.effect,Exchange.args,obs.args]
      simp [call,nr,flags]
    · rw [Exchange.change,Exchange.args,obs.args] at none
      simp [call,nr,ptr] at none
  rw [Exchange.change] at none
  rw [Exchange.effect]
  split <;> first | rfl | contradiction | (rename_i nr; simp [nr] at none)

theorem decode (hit : row ∈ rs) :
    row.effect w = row.step.map (label a wr bs) := by
  rw [Row.effect,Row.step]
  cases raw : row.syscall with
  | none => rfl
  | some s =>
    rw [Option.bind_some,Option.bind_some,Exchange.step]
    by_cases close : s.args.number = 3
    · simp [Exchange.effect,close,label]
    rw [ite_eq_right close]
    cases change : s.change with
    | some c => exact pub.changed hit raw change
    | none => exact pub.unchanged hit raw change close

omit pub in
private theorem project {α : Type} {l : List Row} {g h : Row → Option α}
    (eq : ∀ row ∈ l, g row = h row) : l.filterMap g = l.filterMap h := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.filterMap_cons,List.filterMap_cons,eq _ List.mem_cons_self,
      ih (fun row hr => eq row (List.mem_cons_of_mem _ hr))]

/-- Projection commutes with any cut, not just the end of the run. -/
theorem effects (hp : List.IsPrefix before rs) :
    before.filterMap (Row.effect w) = (before.filterMap Row.step).map (label a wr bs) := by
  rw [List.map_filterMap]
  exact project fun _ h => pub.decode (hp.subset h)

theorem packets_at (hp : List.IsPrefix before rs) :
    (before.filterMap Row.step).filterMap omitClose = (before.map Row.event).filterMap packet := by
  rw [List.filterMap_filterMap,List.filterMap_map]
  apply project
  intro r hit
  obtain ⟨_,step⟩ := pub.event (hp.subset hit)
  rw [Function.comp_apply,step,closeStep]
  cases h : closePacket r.event with
  | none => cases packet r.event <;> rfl
  | some pair =>
    rw [closePacket] at h
    split at h
    · rename_i called
      simp [packet,called.1,called.2,omitClose]
    · contradiction

theorem changes_at (hp : List.IsPrefix before rs) :
    before.filterMap Row.change = (before.map Row.event).filterMap packet := by
  rw [List.filterMap_map]
  exact project fun _ h => (pub.event (hp.subset h)).1

theorem script_effects :
    (exchanges rs).filterMap (Exchange.effect w) = (closeScript bs wr).map (label a wr bs) := by
  rw [exchanges,List.filterMap_filterMap,← pub.closes]
  exact pub.effects (List.prefix_refl rs)

end Publication

end FormLang.Stage2.HostedFile.Journal
