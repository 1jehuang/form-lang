import FormLang.Stage2.ProofFileDecode

/-!
# Directory observations at an arbitrary syscall prefix

The observer reads only the physical exchanges. Neither a file-service
verdict nor a caller-supplied list of operations is part of the observer.
The directory is the local synchronous interpretation of those exchanges.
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


variable {xs : List Exchange}

/-- The contents left by a write may differ from the bytes requested. -/
def observe (w : Window) (d : Directory) (f : Device) (xs : List Exchange) : Local :=
  (xs.filterMap (Exchange.effect w)).foldl (Local.apply f) ⟨d,none⟩

def renamed (xs : List Exchange) : Bool :=
  xs.any fun s => s.args.number == 264 && s.rc == 0

theorem observe_exchanges : observe w d f (exchanges rs) = localRun w d f rs := by
  rw [observe,exchanges,List.filterMap_filterMap]
  rfl

namespace Publication
variable (pub : Publication seed w x m rd wr t rs y a bs)
include pub

theorem replay_at (hp : List.IsPrefix before rs) :
    (observe w d f (exchanges before)).entries = replay d a wr f (before.map Row.event) := by
  have script := hp.filterMap Row.step
  rw [pub.closes] at script
  rw [observe_exchanges,localRun,pub.effects hp,local_prefix script,pub.packets_at hp]
  rfl

theorem released : (observe w d f (exchanges rs)).binding = none := by
  rw [observe,pub.script_effects,local_final]

/-- Only renameat can commit. In particular renameat2 never occurs. -/
theorem renamed_at (hp : List.IsPrefix before rs) :
    renamed (exchanges before) = true ↔
      ∃ p, Mutation.rename p 0 ∈ (before.map Row.event).filterMap packet := by
  rw [renamed,List.any_eq_true,←pub.changes_at hp]
  simp only [Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨s,mem,nr,rc⟩
    obtain ⟨r,hit,raw⟩ := List.mem_filterMap.mp mem
    exact ⟨s.args.arg1,List.mem_filterMap.mpr ⟨r,hit,by simp [Row.change,raw,Exchange.change,nr,rc]⟩⟩
  rintro ⟨p,mem⟩
  obtain ⟨r,hit,found⟩ := List.mem_filterMap.mp mem
  obtain ⟨s,raw,change⟩ := Option.bind_eq_some_iff.mp found
  have obs := pub.observed (hp.subset hit) raw
  have ne : s.args.number ≠ 316 := by
    rw [Exchange.args,obs.args]
    exact no_exclusive pub.native.post pub.prepare pub.mode (List.mem_map_of_mem (hp.subset hit)) obs.command
  refine ⟨s,exchange_mem hit raw,?_⟩
  rw [Exchange.change] at change
  split at change
  · split at change <;> cases change
  · cases change
  · cases change
  · rename_i nr
    exact ⟨nr,(Mutation.rename.inj (Option.some.inj change)).2⟩
  · contradiction
  · cases change

theorem renamed_iff_pass : renamed (exchanges rs) = true ↔ t.mem 50005 = 1 := by
  rw [pub.renamed_at (List.prefix_refl rs),pub.pass,pub.changes_at (List.prefix_refl rs)]

/-- One observation fixes both bytes and status for public success, not
conversely: unchanged old bytes may already equal the proposed content. -/
theorem contents (os : Storage w d f (exchanges rs)) (moved : renamed (exchanges rs) = true) :
    f.writeError = none ∧ f.readError = none ∧ f.contents = bs := by
  have ok := (pub.native.post.write_pass pub.prepare).mp (pub.renamed_iff_pass.mp moved)
  rw [pub.mode] at ok
  obtain ⟨we,re,checked,_⟩ := (Install.transport_iff pub.cap ((pub.storage os ok.1).2)).mp ok.2
  have stage := ((HostFile.verify_exact ..).mp checked).2
  simp only [NativeFileProtocol.stage,Option.bind_eq_bind,Option.bind_some] at stage
  split at stage
  · exact ⟨we,re,Option.some.inj stage⟩
  · contradiction

/-- No assumption about the correctness of the transferred bytes. -/
theorem public_entry : (observe w d f (exchanges rs)).entries (target a) =
    if renamed (exchanges rs) then some f.contents else d (target a) := by
  simp only [pub.replay_at (List.prefix_refl rs),replay_target pub.schedule,
    pub.renamed_at (List.prefix_refl rs),renamed_iff pub.schedule]

theorem private_entry : (observe w d f (exchanges rs)).entries (stage a wr) =
    if Write.opened 3 wr.opening then
      if (moving bs wr = true ∧ wr.commit.rename.rc = 0) ∨
         (cleaning bs wr = true ∧ wr.clean.unlink.rc = 0) then none
      else if Write.started 3 wr.opening then some f.contents else some []
    else d (stage a wr) := by
  rw [pub.replay_at (List.prefix_refl rs),replay_stage pub.schedule]

/-- A cut after any raw syscall, including short transfers and failed
closes. The target changes only on the successful rename. -/
theorem at_prefix (hp : List.IsPrefix xs (exchanges rs)) :
    (observe w d f xs).entries (target a) =
      (if renamed xs then some f.contents else d (target a)) ∧
    ∀ k, k ≠ target a → k ≠ stage a wr → (observe w d f xs).entries k = d k := by
  obtain ⟨rest,cut⟩ := hp
  obtain ⟨before,after,rfl,rfl,_⟩ := List.filterMap_eq_append_iff.mp cut.symm
  have pre := List.prefix_append before after
  rw [pub.replay_at pre]
  refine ⟨?_,fun _ ht hs => replay_frame ht hs⟩
  have prior := pub.renamed_at pre
  by_cases no : renamed (exchanges before) ≠ true
  · rw [ite_eq_right no]
    exact replay_before (fun seen => no (prior.mpr seen))
  have yes : renamed (exchanges before) = true := by simpa using no
  have hit := prior.mp yes
  have done := (replay_prefix (d := d) (a := a) (f := f) pub.schedule (pre.map Row.event)).2 hit
  have full := (pub.renamed_at (List.prefix_refl _)).mpr
    (by obtain ⟨p,h⟩ := hit; exact ⟨p,((pre.map Row.event).filterMap packet).subset h⟩)
  rw [ite_eq_left yes,← done,←pub.replay_at (List.prefix_refl _),pub.public_entry,ite_eq_left full]

end Publication

end FormLang.Stage2.HostedFile.Journal
