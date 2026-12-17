import FormLang.Stage2.LinuxStartOrdinary
import FormLang.Stage2.LinuxStartGuest
import FormLang.Stage2.LinuxStartReads
import FormLang.Stage2.LinuxStartTruth

/-!
# Ordinary ELF command: one source-to-install statement

The two indices of Process come from the mounted input. Do not add a
plan, approved transcript, measured checker, successful exit, assumed
output or abstract installation result to the inputs of this theorem.
Storage and the mathematical size bounds are used only for the
corresponding projections of the result. Missing measurement has no
invented reply, exit or file effect.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Deep Window Event Action)
open HostedDriver (Build Transfer Thread Conclusion service implementation)
open HostedFile.Journal
open HostedFile.Install (Device)
open HostFile (Directory)
open ProofGate (receiptAny)
open ProofInbox (regular)

universe v
variable {j : Build} {w : Window} {prog file : Bytes} {x final : State} {k : Transfer}
  {logs pre : List Event} {ev : Event} {snap : TermQuote.Snapshot} {rs : List Row}
  {d : Deep w 256} {e : Deep d.host 256}

open HostedCompile (admission)
open TermKernel (Sizes)

/-- Public result computed by replay of the actual syscall prefix. An
already-equal old file is not a certificate of a successful rename. -/
def Delivery (j : Build) (w : Window) (final : State) (ev : Event)
    (snap : TermQuote.Snapshot) (file : Bytes) (rs : List Row) : Prop :=
  let xs := exchanges rs
  let exit := (final.reg .rdi).toNat
  (exit = 0 ↔ renamed xs = true) ∧
    ∀ {dir : Directory} {dev : Device}, Storage w dir dev xs →
      let result := observe w dir dev xs
      let name := target j.target
      result.binding = none ∧
      ((exit = 1 ∧ result.entries name = dir name) ∨
       (exit = 0 ∧ result.entries name = some file ∧ result.entries (stage j.target j.wr) = none ∧
        dev.contents = file ∧ TermQuote.fields snap 2 = Artifact.codes (dev.contents.drop 0x5000) ∧
        receiptAny j.seed (regular j.world) j.input.path (transcript j ev) dev.contents = true ∧
        Cold j ev dev.contents))

theorem Issued.delivery (h : Issued.{v} j d e prog x final k logs pre ev snap file rs) :
    Delivery j e.host final ev snap file rs := by
  refine ⟨h.success,?_⟩
  intro dir dev os
  obtain ⟨closed,entry,_,_,effect⟩ := h.final_state os
  refine ⟨closed,?_⟩
  by_cases ok : (final.reg .rdi).toNat = 0
  · obtain ⟨clear,_,_,bytes⟩ := effect ok
    refine .inr ⟨ok,entry.trans (ite_eq_left ok),clear,bytes,?_⟩
    rw [bytes]
    exact ⟨h.submission.proof.quoted.2.1,h.submission.mounted,h.submission.cold⟩
  exact .inl ⟨h.status.trans (ite_eq_right (mt h.success.mpr ok)),entry.trans (ite_eq_right ok)⟩

/-- Instantiate the term interpretation *after* fixing the physical
submission. This same snapshot and file appear in Delivery above. -/
theorem Issued.truth {V : Type v} (h : Issued.{v} j d e prog x final k logs pre ev snap file rs)
    (exit : (final.reg .rdi).toNat = 0) (H : Sizes V) :
    InstalledTruth H H.natModel j k pre ev snap file := by
  have sub := h.submission
  refine ⟨sub,sub.receipt.prepared,sub.proof.quoted,
    ProofGate.replay_iff.mpr ⟨j.plan,sub.claims.source,sub.claims.checked⟩,
    fun pos kind => sub.truth_at H pos kind,?_⟩
  intro dir dev os
  obtain ⟨status,entry,_,bytes⟩ := sub.projection h.command os
  exact ⟨status.mpr exit,entry.trans (ite_eq_left exit),bytes exit,
    by rw [bytes exit]; exact sub.proof.quoted.2.1⟩

/-- All planned outcomes. The normalizer exists at the incomplete cut,
which is inside the proof driver. Compiler refusal issues no publisher.
Only the submitted branch interprets a directory. -/
def Audited (j : Build) (w : Window) (prog : Bytes) (x : State) : Prop :=
  (∃ r, Interrupted j w prog x r) ∨
  ∃ final k logs, Completed.{v} j w prog x final k logs ∧
    ((k.result 75 ≠ 0 ∧ (final.reg .rdi).toNat = 1 ∧ k.packets = [] ∧
      ∀ ev ∈ k.issued ++ logs, ev.command ≠ 20) ∨
     ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ pre ev snap file rs,
       Issued.{v} j d e prog x final k logs pre ev snap file rs ∧
       Delivery j e.host final ev snap file rs)

theorem Completed.audited (run : Completed.{v} j w prog x final k logs) : Audited.{v} j w prog x := by
  refine .inr ⟨final,k,logs,run,?_⟩
  rcases run.journal with bad | ⟨d,e,pre,ev,snap,file,rs,h⟩
  · exact .inl bad
  exact .inr ⟨d,e,pre,ev,snap,file,rs,h,h.delivery⟩

/-- The ordinary command begins with the verified seed, process and
mount premises of Machine. The placeholder file and plan indices of j
are never used as evidence of a successful acquisition. -/
theorem Machine.toolchain (h : Machine j w prog x) :
    (admission j.input = none ∧ ∃ final k logs, FailureHistory j w prog x final k logs ∧
      EarlyReport j w prog x final k logs) ∨
    ∃ files p, admission j.input = some p ∧ Setup (indexed j files p) w prog x ∧
      Audited.{v} (indexed j files p) w prog x := by
  have path := h.partition.{v}
  generalize ProofInbox.load (ProofInbox.observations j.input.env) j.input.path = files at path
  generalize admission j.input = plan at path
  cases path with
  | read bad report => exact .inl ⟨rfl,_,_,_,bad.toFailureHistory,report⟩
  | «module» _ _ bad report => exact .inl ⟨rfl,_,_,_,bad.toFailureHistory,report⟩
  | planned setup _ _ _ result =>
    refine .inr ⟨_,_,rfl,setup,?_⟩
    rcases result with gap | ⟨_,_,_,run⟩
    · exact .inl gap.interrupted
    exact run.audited

end FormLang.Stage2.LinuxStart
