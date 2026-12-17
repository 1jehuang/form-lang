import FormLang.Stage2.LinuxStartMeaning
import FormLang.Stage2.TermUniverseExternal

/-!
# A fixed countable interpretation for successful Linux commands

The mathematical hypothesis is a hierarchy of cardinal bounds. It is
independent of the command, file, source position and proof transcript.
Replay checks the submitted data, not whether the guest ran. Only the
public destination and device conclusions require the storage contract.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State)
open HostPort (Window Event)
open HostedDriver (Build Transfer publicResult)
open HostedFile.Install (OS)
open ProofDriver (Called checked frame Same)
open ProofDriver.Budget (ports)
open ProofGate (termJob)
open ProofTerms (Realizer OrderedRun)
open TermKernel (Sizes Conv Model Term)
open SelfHost (At)

universe v
variable {V : Type v} {j : Build} {k : Transfer} {pre logs : List Event} {ev : Event}
  {snap : TermQuote.Snapshot} {file prog : Bytes} {w : Window} {x final : State}

/-- The pre-reduction declaration, including application of its own witness
to arbitrary semantic arguments of a convertible product. -/
structure RawMeaning {D : Type v} (M : Model D) (raw : TermKernel.Decl) : Prop where
  satisfies : M.Satisfies raw
  independent : ∀ ρ τ, M.eval ρ raw.target = M.eval τ raw.target ∧
    M.eval ρ raw.witness = M.eval τ raw.witness
  specialize : ∀ a b, Conv raw.target (.pi a b) → ∀ ρ x, M.mem x (M.eval ρ a) →
    M.mem (M.app (M.eval ρ raw.witness) x) (M.eval (Model.push x ρ) b) ∧
    (raw.kind = .thm → M.Holds (M.eval (Model.push x ρ) b))

/-- Both interpretations concern the same source trees, checked slot and
physical root. Truth comparison uses unrelated environments, even though
it is the checked reducts, not the raw operands, that are known closed. -/
def HeapTruth (H : Sizes V) (N : Model Nat) (j : Build) (ev : Event) (snap : TermQuote.Snapshot)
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
    RawMeaning M ⟨row.kind,entry.level,target,witness⟩ ∧
    RawMeaning N ⟨row.kind,entry.level,target,witness⟩ ∧
    ∀ ρ τ, (N.Holds (N.eval ρ target) ↔ M.Holds (M.eval τ target)) ∧
      (N.Holds (N.eval ρ witness) ↔ M.Holds (M.eval τ witness))

theorem Submission.truth_at (sub : Submission.{v} j k pre ev snap file) (H : Sizes V)
    {front rest : List ProofSource.Decl} {d : ProofSource.Decl}
    (occurs : j.plan.source.decls = front ++ d :: rest) (kind : d.rule = .term) :
    HeapTruth H H.natModel j ev snap (front.filter (fun d => d.rule == .term)).length d := by
  obtain ⟨call,m,u,left,f,table,row,entry,target,witness,ok,same,verified,one,run,h,cells,
    sat,independent,specialize⟩ := sub.term_at H occurs kind
  refine ⟨call,m,u,left,f,table,row,entry,target,witness,ok,same,verified,one,run,h,cells,
    ⟨sat,independent,specialize⟩,⟨h.semantic H.natModel,h.eval_independent H.natModel,
      fun _ _ => h.specialize H.natModel⟩,fun ρ τ => ⟨h.nat_truth H ρ τ,?_⟩⟩
  rw [H.natModel.eval_red h.witnessRed,H.interpretation.eval_red h.witnessRed]
  exact H.nat_truth h.certified.closed.1 ρ τ

/-- One actual request. The inherited `mounted` and `cold` checks and the
snapshot replay below do not depend on the existence of a storage world.
The quote is of the application bytes, not the ELF header. -/
structure InstalledTruth (H : Sizes V) (N : Model Nat) (j : Build) (k : Transfer)
    (pre : List Event) (ev : Event) (snap : TermQuote.Snapshot) (file : Bytes) : Prop
    extends Submission.{v} j k pre ev snap file where
  prepared : HostPath.prepare k.publish.before = some (j.target,file)
  quoted : snap.source = j.plan.source.program ∧ TermQuote.fields snap 2 = Artifact.codes (file.drop 0x5000) ∧
    At k.result 2100000 snap.image ∧ At k.result 3705120 snap.payload ∧ At k.result 800000 snap.source
  replay : ProofGate.replay true j.files snap (transcript j ev) = true
  truth_at : ∀ {front rest : List ProofSource.Decl} {d},
    j.plan.source.decls = front ++ d :: rest → d.rule = .term →
    HeapTruth H N j ev snap (front.filter (fun d => d.rule == .term)).length d
  installed : ∀ {dir device}, OS dir j.target file j.wr device →
    let result := publicResult dir j.target file j.wr device
    result.1 = true ∧ result.2 (HostPath.key j.target.name) = some file ∧ device.contents = file ∧
    TermQuote.fields snap 2 = Artifact.codes (device.contents.drop 0x5000)

/-- Fix the submission first: clients with a physical file journal must
not have to pick a second command or an independently chosen snapshot. -/
theorem Submission.installed_truth (sub : Submission.{v} j k pre ev snap file)
    (run : Command j w prog x final k logs) (exit : (final.reg .rdi).toNat = 0) (H : Sizes V) :
    InstalledTruth H H.natModel j k pre ev snap file := by
  have quoted := sub.proof.quoted
  refine ⟨sub,sub.receipt.prepared,quoted,
    ProofGate.replay_iff.mpr ⟨j.plan,sub.claims.source,sub.claims.checked⟩,
    fun occurs kind => sub.truth_at H occurs kind,?_⟩
  intro dir device os
  obtain ⟨status,entry,_,bytes⟩ := sub.projection run os
  exact ⟨status.mpr exit,entry.trans (ite_eq_left exit),bytes exit,
    by rw [bytes exit]; exact quoted.2.1⟩

theorem Completed.installed_truth (run : Completed.{v} j w prog x final k logs)
    (exit : (final.reg .rdi).toNat = 0) (H : Sizes V) :
    ∃ pre ev snap file, InstalledTruth H H.natModel j k pre ev snap file := by
  obtain ⟨pre,ev,snap,file,sub,_⟩ := run.installed exit
  exact ⟨pre,ev,snap,file,sub.installed_truth run.command exit H⟩

open TermKernel.CardinalCuts in
/-- The model is selected before any command or installation. No hierarchy
existence, successful exit, or satisfaction of the OS contract is asserted. -/
theorem installed_truth_of_bounds (κ : Nat → Type v) (inf : ∃ f : Nat → κ 0, Function.Injective f)
    (step : ∀ i, Smaller (κ i) (κ (i+1)))
    (regular : ∀ i {A : Type v} {B : A → Type v}, Smaller A (κ i) →
      (∀ x, Smaller (B x) (κ i)) → Smaller (Sigma B) (κ i))
    (strong : ∀ i {A : Type v}, Smaller A (κ i) → Smaller (A → Prop) (κ i)) :
    let H := (ofBounds κ inf step regular strong).sizes
    ∃ N : Model Nat,
      (∃ p q, N.mem p (N.univ 0) ∧ N.mem q (N.univ 0) ∧
        (∀ x, ¬ N.mem x p) ∧ ∀ x, N.mem x q) ∧
      (∀ ρ, let bot := Term.pi (.sort 0) (.var 1)
        N.mem (N.eval ρ bot) (N.univ 0) ∧ N.mem (N.eval ρ (.pi bot bot)) (N.univ 0) ∧
          (∀ x, ¬ N.mem x (N.eval ρ bot)) ∧ ∀ x, N.mem x (N.eval ρ (.pi bot bot))) ∧
      ∀ {j w prog x final k logs}, Completed.{v} j w prog x final k logs → (final.reg .rdi).toNat = 0 →
        ∃ pre ev snap file, InstalledTruth H N j k pre ev snap file := by
  let H := (ofBounds κ inf step regular strong).sizes
  obtain ⟨_,_,he,_,empty,_⟩ := H.nat_nontrivial
  exact ⟨H.natModel,H.nat_nontrivial,H.natModel.closed_extremes he empty,
    fun run exit => run.installed_truth exit H⟩

end FormLang.Stage2.LinuxStart
