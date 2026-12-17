import FormLang.Stage2.HostedDriverReceipt
import FormLang.Stage2.HostedDriverDiagnosticPrint

/-!
# Normal driver through its actual reporting tail

The status statement and exclusion of later publication do not depend
on treating a refused log packet as a successful physical write. Bounds
on the failure text are needed separately, for word-to-byte lowering.
-/
namespace FormLang.Stage2.HostedDriver
open Artifact (Bytes)
open HostPath (Parts)
open HostPort (Bounded Fits)
open ProofGate (From Files)
open HostedCompile (Finished PendingAudit Transaction FileCall FileRun Invoked)
open HostedCompile.Resolve (DriverWord)
open HostedFile (ReadReplies WriteReplies)
open Entry (header Ready)

variable {j : Build} {x s t : St} {k : Transfer} {z : HostedCompile.St} {f : HostedFile.St}
  {es fs gs pre : List Event} {ev : Event} {snap : TermQuote.Snapshot} {file : Bytes}


abbrev SuccessLog (j : Build) (k : Transfer) :=
  LogReport k.caller k.result k.reply j.input.path j.target.raw

structure Conclusion (j : Build) (x : St) (k : Transfer) (t : St) (logs : List Event) : Prop where
  hand : HandOff j x k
  tail : Run (destination k.result k.reply) k.final B.halt t logs
  success : k.Passed → SuccessLog j k t logs ∧ LogReady k.reply j.input.path j.target.raw
  failure : ¬k.Passed → Diagnostic k.final t logs

theorem HandOff.conclude (h : HandOff j x k) (o : Origin j) : ∃ t logs, Conclusion j x k t logs := by
  by_cases pass : k.Passed
  · obtain ⟨_,_,_,_,receipt⟩ := h.receipt o pass.1
    have keep := h.frame pass.1
    have ready := h.launch.ready
    have source := ready.source.transfer ready.sourceEnd keep
    have target := ready.target.transfer ready.targetEnd keep
    have size : k.reply 73 ≤ 8388608 := by rw [receipt.size.1]; exact receipt.size.2
    have lit : ∀ i, (1000 ≤ i ∧ i < 3000) ∨ (300000 ≤ i ∧ i < 332768) →
        k.reply i = header k.caller i := by
      intro i hi
      exact keep _ (by unfold DriverWord; omega)
    have can : LogReady k.reply j.input.path j.target.raw := by
      refine ⟨ready.sourceNonempty,ready.targetNonempty,?_,ready.elf.transfer (by decide) lit,
        ready.bytes.transfer (by decide) lit⟩
      intro i lo hi
      rw [keep i (by unfold DriverWord; omega)]
      exact ready.static i lo hi
    obtain ⟨t,logs,path,report⟩ := success_log k.caller k.result source target size
    refine ⟨t,logs,h,?_,fun _ => ⟨report,can⟩,fun bad => (bad pass).elim⟩
    simp only [destination,Transfer.final,finish,pass.1,pass.2,true_and,ite_true]
    exact path
  have err := h.refused pass
  obtain ⟨t,logs,path,report⟩ := fail_diagnostic k.final (by omega) (by omega)
  exact ⟨t,logs,h,by unfold Transfer.Passed at pass; rw [destination,ite_eq_right pass]; exact path,fun p => (pass p).elim,fun _ => report⟩

namespace Conclusion
variable (c : Conclusion j x k t es)
include c

theorem path : Run B.entry x B.halt t (k.issued ++ es) := c.hand.path.trans c.tail

theorem status : t.mem 64 = if k.Passed then 0 else 1 := by
  by_cases yes : k.Passed
  · rw [ite_eq_left yes]; exact (c.success yes).1.status
  exact (c.failure yes).status.trans c.hand.status

theorem pass : t.mem 64 = 0 ↔ k.Passed := by
  rw [c.status]; split <;> simp_all only [iff_self, Nat.one_ne_zero]

theorem only_logs : ∀ e ∈ es, e.command = if k.Passed then 2 else 3 := by
  intro e hit
  by_cases yes : k.Passed
  · rw [ite_eq_left yes]; exact ((c.success yes).1.logs e hit).command
  rw [ite_eq_right yes]
  exact ((c.failure yes).logs e hit).command

theorem replies : HostPort.Replies (k.issued ++ es) := by
  refine List.forall_mem_append.mpr ⟨c.hand.answers,?_⟩
  by_cases yes : k.Passed
  · exact (c.success yes).1.replies
  exact (c.failure yes).replies

/-- This describes the actual sequence of outer calls, including when the
file service rejected the candidate. No command can follow the logs. -/
theorem commands : (k.issued ++ es).map HostPort.Event.command =
    23 :: (if k.result 75 = 0 then [20] else []) ++
      List.replicate es.length (if k.Passed then 2 else 3) := by
  have h : es.map HostPort.Event.command = List.replicate es.length (if k.Passed then 2 else 3) := by
    exact List.map_eq_replicate_iff.mpr c.only_logs
  rw [List.map_append,h,Transfer.issued,events]
  split <;> rfl

theorem no_publish (bad : k.result 75 ≠ 0) :
    k.packets = [] ∧ ∀ e ∈ k.issued ++ es, e.command ≠ 20 := by
  refine ⟨c.hand.absent bad,?_⟩
  intro e hit
  rcases List.mem_append.mp hit with head | rest
  · rw [Transfer.issued,events,ite_eq_right bad,List.mem_singleton] at head
    subst e; exact of_decide_eq_true rfl
  rw [c.only_logs _ rest]
  split <;> decide

end Conclusion

end FormLang.Stage2.HostedDriver
