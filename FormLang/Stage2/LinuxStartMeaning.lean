import FormLang.Stage2.LinuxStartProcess
import FormLang.Stage2.TermUniverseModel

/-!
# Interpreting the terms in a mounted build

The heap root, parser row, source position and raw witness are from one
ordered final term job, on the same snapshot as the submitted ELF. Use
the concrete extensional interpretation from a set-size hierarchy. The
hierarchy is an explicit mathematical hypothesis, not a postulate about
the checker or an assumption of a model satisfying the desired result.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Window Stack Deep view Event)
open HostPort.Nested (Isolated)
open HostedDriver (Build Origin Transfer St Conclusion HandOff Blame Motion service implementation depth)

variable {j : Build} {w : Window} {prog : Bytes} {x y z a b final : State}
  {t : St} {k : Transfer} {pc : Nat} {logs : List Event} {d : Deep w 256}

open HostPort (Action)
open HostedDriver (Thread)
open HostedCompile (fetch)
open HostedCompile.Resolve (names)
open ProofGate (FirstFault)
open ProofDriver.Budget (ports)

variable {pre post : List Event} {ev : Event} {file : Bytes} {snap : TermQuote.Snapshot}
universe v

open ProofTerms (Realizer OrderedRun lines)
open ProofGate (termJob)
open ProofDriver (Called checked frame Same)
open TermKernel (Sizes Conv Model)
open SelfHost (At)

/-- Even a failed proof inspects the eventual **application** bytes,
not the ELF header and not a recompiled version of the source. -/
theorem Decided.quoted (c : Decided j k pre ev snap file) :
    snap.source = j.plan.source.program ∧ TermQuote.fields snap 2 = Artifact.codes (file.drop 0x5000) ∧
    At k.result 2100000 snap.image ∧ At k.result 3705120 snap.payload ∧ At k.result 800000 snap.source := by
  obtain ⟨_,_,_,front,post,_⟩ := c.checked.chain
  obtain ⟨_,_,_,_,same⟩ := post.descriptor front.source
  obtain ⟨t,built,_⟩ := post.chain
  refine ⟨?_,?_,same⟩
  · rw [← built.product.snapshot]; rfl
  rw [← built.product.snapshot,← built.product.bytes,built.product.valid.split]
  simp only [TermQuote.fields,HostedCompile.packet,TermQuote.payloadBytes,Artifact.codes,
    Backend.Rv64.words32,List.flatMap_append]
  have len : (ProofDriver.read t.mem 22020096 5120 |>.flatMap (Backend.Rv64.le · 4)).length = 0x5000 := by
    simpa only [TermQuote.payloadBytes,List.length_map,ProofDriver.read_length] using
      TermQuote.payloadBytes_length (ProofDriver.read t.mem 22020096 5120)
  rw [List.drop_append_of_le_length (by omega),List.drop_eq_nil_of_le (by omega),List.nil_append]

variable {V : Type v} {dcl : ProofSource.Decl} {front rest : List ProofSource.Decl}

/-- Keep the parser frame, the kernel output words and the actual heap
cells of the compacted declaration table together with its semantics. -/
def Interpreted (H : Sizes V) (j : Build) (ev : Event) (snap : TermQuote.Snapshot)
    (index : Nat) (d : ProofSource.Decl) : Prop :=
  let io := ports j.seed j.fuel
  let job := termJob j.plan
  let M := H.interpretation
  Called ev.before io job ∧
  ∃ m u left f table row entry target witness,
    TermHeap.Accept m u left ∧ Same (checked ev.before io job) u.mem ∧
    TermHeap.Verified m u left table ∧ u.mem 524287 = 1 ∧
    OrderedRun true snap j.plan (some (frame ev.before io job)) f table ∧
    Realizer true snap j.plan f table index d row entry target witness ∧
    TermHeap.Cells u (TermCompact.root (index+index)) ⟨entry.witness,entry.target⟩ ∧
    M.Satisfies ⟨row.kind,entry.level,target,witness⟩ ∧
    (∀ ρ τ, M.eval ρ target = M.eval τ target ∧ M.eval ρ witness = M.eval τ witness) ∧
    ∀ a b, Conv target (.pi a b) → ∀ ρ x, M.mem x (M.eval ρ a) →
      M.mem (M.app (M.eval ρ witness) x) (M.eval (Model.push x ρ) b) ∧
      (row.kind = .thm → M.Holds (M.eval (Model.push x ρ) b))

theorem Submission.term_at (sub : Submission.{v} j k pre ev snap file) (H : Sizes V)
    (occurs : j.plan.source.decls = front ++ dcl :: rest) (kind : dcl.rule = .term) :
    Interpreted H j ev snap (front.filter (fun d => d.rule == .term)).length dcl := by
  let i := (front.filter (fun d => d.rule == .term)).length
  have pos : (lines j.plan)[i]? = some dcl := by
    have ord := sub.claims.terms (List.mem_iff_append.mpr ⟨front,rest,occurs⟩) kind
    obtain ⟨_,_,_,_,_,_,_,job,_⟩ := ord
    unfold i
    rw [job.order,occurs,List.filter_append,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    simp [kind]
  rcases sub.heap with ⟨empty,_⟩ | ⟨_,_,call,m,u,left,f,table,_,_,ok,same,run,verified,_,one,_,rows⟩
  · simp [empty] at pos
  obtain ⟨row,entry,target,witness,h,cells,sat⟩ := rows pos
  exact ⟨call,m,u,left,f,table,row,entry,target,witness,ok,same,verified,one,run,h,cells,
    sat H.interpretation,h.eval_independent H.interpretation,fun _ _ => h.specialize H.interpretation⟩

end FormLang.Stage2.LinuxStart
