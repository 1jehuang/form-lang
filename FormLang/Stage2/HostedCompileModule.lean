import FormLang.Stage2.HostedCompileContinuation
import FormLang.Stage2.HostedCompileSupply
import FormLang.Stage2.ModuleGuest

/-!
# Normalized sections to checked proof jobs

The sections fit because they came from the one admitted resolution, not
because a caller supplied the right count. Native slot 16 receives the
saved and restored pair. Its actual return provides every job byte and
all three header words consumed by the rest of the compiler.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofDriver
open LinuxExec.Staging (window)
open LinuxExec (view)
open LinuxSeed (guestWords)
open ProofImports (File Snapshot)
open ProofInbox (cursor records)

variable {files : List File} {xs : List Nat} {a : Nat} {m g : RAM} {s : St}

namespace Resolve
open HostedProof (reply Reset Guest Dispatch guest_reply reply_low)
open Assemble (counter)

variable {i : Nat} {t : St}
open ProofInbox (Path Root suffix cursor records wire Batch ReadCall ReadRounds observations)
open SiblingName (Apart)
open ProofJobs (Cells)
open Artifact (Bytes)

variable {seed : Bytes} {q : Path} {r : Root} {u : St} {more : List File}
open ProofImports (stems)

variable {src imp root : Cells} {e : ProofInbox.Metadata.Inputs} {world : ProofInbox.Directory}
  {es fs : List Event} {obs : ProofInbox.Observations}
open ProofGate (From)
open ProofSource (Plan Planned)
open ProofImports (Resolved)
variable {p : Plan}

structure Normalized (seed : Bytes) (p : Plan) (s t : St) (es : List Event) : Prop where
  path : Run B.resolved s B.after_242 t es
  localCalls : Locals seed es
  commands : es.map HostPort.Event.command = [1,16]
  ready : ModuleReady p t
  args : Arguments s t
  span_bound : (Normalize.span p.source.sections.1 p.source.sections.2).length ≤ 786434
  dispatch : ∃ reset ev g, es = [reset,ev] ∧ Reset reset ∧
    Dispatch 16 (Normalize.input p.source.sections.1 p.source.sections.2) g ev ∧ Guest t.mem g

theorem normalized (ok : LinuxSeed.verify seed = true) (h : Closed s imp root)
    (res : Resolved true files imp root) (plan : Planned true imp root p) :
    ∃ t es, Normalized seed p s t es := by
  have src : From true files p := .intro res plan
  obtain ⟨_,clean,bytes⟩ := res.bounds
  have finite : ∀ c ∈ Normalize.span imp root, c < 2^64 :=
    List.forall_mem_append.mpr ⟨fun c hit => Nat.lt_of_le_of_lt (clean c hit).2 (by decide),
      List.forall_mem_cons.mpr ⟨by decide,Large.terminated _ bytes⟩⟩
  obtain ⟨large,data⟩ := Normalize.fresh h.bound finite
  let m := Normalize.input imp root
  have input : ModuleGuest.Input imp root (ModuleGuest.named window (Budget.start m)) := ⟨large,data⟩
  obtain ⟨y,done⟩ := ModuleGuest.verified_plan ok (Budget.entry _) plan input
  obtain ⟨_,_,addr,steps⟩ := done.steps
  have back := Returned.sparse (Large.fits (a := 8500000) finite) addr steps
  let g := (view window y).mem
  obtain ⟨a,b,path,rst,dispatch⟩ := Normalize.invoke h.toInput g
  have frame := Normalize.frame h.toInput g
  have room : 1048576 + p.emit.bytes.length ≤ 16777216 := by
    have := (Jobs.bounds src).total
    omega
  have job : Jobs.Input p (Normalize.returned s imp root g) :=
    ⟨frame.kind,frame.base,frame.serial,(frame.guest 524286 (by decide)).trans done.status,
      (frame.guest 524287 (by decide)).trans done.size,(frame.guest 524285 (by decide)).trans done.count,
      map_span frame.guest done.bytes room⟩
  refine ⟨_,[a,b],path,?_,?_,⟨job,frame.image.trans h.image,?_,frame.internal.trans h.internal,
    frame.mode,frame.clear.trans h.clear⟩,?_,?_,?_⟩
  · intro ev hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact .reset rst
    · exact back.served dispatch
  · simp only [List.map_cons,List.map_nil,rst.command,dispatch.command]
  · rw [frame.ext]; exact h.ext
  · intro i cell
    unfold DriverWord at cell
    exact Normalize.low s imp root g (by omega) (by omega) (.inl (by omega))
  · rw [plan.parsed.exact]; exact h.bound
  · rw [plan.parsed.exact]; exact ⟨a,b,g,rfl,rst,dispatch,frame.guest⟩

end Resolve
end FormLang.Stage2.HostedCompile
