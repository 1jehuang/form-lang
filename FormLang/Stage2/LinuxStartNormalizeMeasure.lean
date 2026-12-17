import FormLang.Stage2.LinuxStartNormalize
import FormLang.Stage2.ProofBudgetRun
import FormLang.Stage2.HostPortGuestTransport

/-!
# Measuring the reached slot-16 guest

The isolated evaluator and the actual dispatcher use different translations.
Replay their returning executions in both directions, keeping the instruction
count and every mapped guest word. The bound starts at guest entry, not at
process start. LinuxExec's verified code, stable translation, ordinary RAM and
uninterrupted execution assumptions are unchanged. A missing bounded return
does not distinguish a fault from exhausting the budget. Returning alone
does not imply that the normalizer accepted the input.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State Steps view returnIP)
open LinuxExec.Staging (window)
open HostPort (Window Deep)
open HostedCompile hiding Event
open ProofDriver (Invocation RAM Same)
open ProofDriver.Budget (invoke)
open ProofJobs (Cells)

variable {seed : Bytes} {w : Window} {f : Deep w 248} {imp root : Cells}
  {site target fuel n : Nat} {sender entered z : State} {r : Invocation}

namespace NormalizerCall

/-- The staged words already fit because they came from the real guest
window. In particular truncation in the sparse evaluator loses no input. -/
private theorem agreement (h : NormalizerCall seed f imp root site sender target entered) :
    (∀ i, i ≤ 26 → (view f.window entered).regs i =
      (view window (ProofDriver.Budget.start (Normalize.input imp root))).regs i) ∧
    Same (view f.window entered).mem
      (view window (ProofDriver.Budget.start (Normalize.input imp root))).mem := by
  refine ⟨fun i hi => (h.start.fresh i hi).trans (ProofDriver.Budget.fresh _ i hi).symm,?_⟩
  intro i hi
  rw [ProofDriver.Budget.word _ hi,← h.staged i hi]
  exact (Nat.mod_eq_of_lt (f.window.word_lt (.ram hi) entered.mem)).symm

/-- A measured return constructs the real guest's return on the caller's
translation, without a supplied reply or a test of the status word. -/
theorem of_invoke (h : NormalizerCall seed f imp root site sender target entered)
    (eval : invoke seed fuel 16 (Normalize.input imp root) = some r) :
    r.count ≤ fuel ∧ ∃ z, Steps seed w.env target entered returnIP z r.count ∧
      Same (view f.window z).mem (view r.window r.final).mem := by
  have ret := (ProofDriver.Budget.invoke_iff h.start.verified).mp eval
  have pc : r.start = target := Nat.add_left_cancel (Option.some.inj (ret.slot.symm.trans h.slot))
  have path := ret.steps
  rw [ret.bank,ret.input,pc] at path
  obtain ⟨_,g⟩ := h.start.guest
  obtain ⟨regs,ram⟩ := h.agreement
  obtain ⟨b,run,out,_⟩ := HostPort.Replay.relocate h.start.verified g
    (ProofDriver.Budget.entry _) h.start.toEntry regs ram path
  rw [ret.bank,← HostPort.Invoke.same_env f]
  exact ⟨ret.count,b,run,out⟩

/-- Conversely the actual endpoint, even on a rejecting return, supplies
the count and the full output of the isolated evaluation. -/
theorem invoke_of_steps (h : NormalizerCall seed f imp root site sender target entered)
    (run : Steps seed w.env target entered returnIP z n) (bound : n ≤ fuel) :
    ∃ r, invoke seed fuel 16 (Normalize.input imp root) = some r ∧ r.count = n ∧
      Same (view f.window z).mem (view r.window r.final).mem := by
  obtain ⟨_,g⟩ := h.start.guest
  obtain ⟨regs,ram⟩ := h.agreement
  rw [← HostPort.Invoke.same_env f] at run
  obtain ⟨b,path,out,_⟩ := HostPort.Replay.relocate h.start.verified g h.start.toEntry
    (ProofDriver.Budget.entry (Normalize.input imp root))
    (fun i hi => (regs i hi).symm) (fun i hi => (ram i hi).symm) run
  refine ⟨⟨window,ProofDriver.Budget.start (Normalize.input imp root),target,n,b⟩,
    (ProofDriver.Budget.invoke_iff h.start.verified).mpr ?_,rfl,fun i hi => (out i hi).symm⟩
  exact ⟨rfl,rfl,h.slot,bound,path⟩

/-- Equality of the bounded observations, indexed by count and guest RAM.
There is no agreement claim about unmapped words or either private stack. -/
theorem invoke_exact (h : NormalizerCall seed f imp root site sender target entered)
    (fuel n : Nat) (out : RAM) :
    (∃ r, invoke seed fuel 16 (Normalize.input imp root) = some r ∧ r.count = n ∧
      Same (view r.window r.final).mem out) ↔
    n ≤ fuel ∧ ∃ z, Steps seed w.env target entered returnIP z n ∧ Same (view f.window z).mem out := by
  constructor
  · rintro ⟨r,eval,rfl,mem⟩
    obtain ⟨bound,b,run,same⟩ := h.of_invoke eval
    exact ⟨bound,b,run,fun i hi => (same i hi).trans (mem i hi)⟩
  rintro ⟨bound,b,run,mem⟩
  obtain ⟨v,eval,count,same⟩ := h.invoke_of_steps run bound
  exact ⟨v,eval,count,fun i hi => (same i hi).symm.trans (mem i hi)⟩

theorem invoke_iff (h : NormalizerCall seed f imp root site sender target entered) (fuel : Nat) :
    (∃ r, invoke seed fuel 16 (Normalize.input imp root) = some r) ↔
    ∃ n z, n ≤ fuel ∧ Steps seed w.env target entered returnIP z n := by
  constructor
  · rintro ⟨r,eval⟩
    obtain ⟨bound,b,run,_⟩ := h.of_invoke eval
    exact ⟨r.count,b,bound,run⟩
  rintro ⟨n,b,bound,run⟩
  obtain ⟨v,eval,_⟩ := h.invoke_of_steps run bound
  exact ⟨v,eval⟩

theorem none_iff (h : NormalizerCall seed f imp root site sender target entered) (fuel : Nat) :
    invoke seed fuel 16 (Normalize.input imp root) = none ↔
    ¬ ∃ n z, n ≤ fuel ∧ Steps seed w.env target entered returnIP z n := by
  rw [← h.invoke_iff fuel]
  cases invoke seed fuel 16 (Normalize.input imp root) <;> simp

end NormalizerCall

open HostedDriver (Build Launch requestState)
open ProofGate (Files)

variable {j : Build} {files : Files} {prog : Bytes} {x : State}

/-- Fix the whole physical prefix before choosing any guest budget. The
reads, reset, compiler CALL and guest entry are the same for all bounds.
No source plan, reply or particular normalizer status is required. -/
theorem Normalizer.measure (h : Normalizer j w prog x files imp root) :
    ∃ y z s, ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 248,
    ∃ pc a ip caller start b n u es reset site sender target entered,
      Loaded j w prog x y z ∧ Launch j (initial w z) s ∧
      Driver.Start j.seed d z pc a ∧
      Steps j.seed d.host.env pc a (ip+31) caller n ∧
      HostCall j.seed e 23 (requestState s).mem ip caller start b ∧
      HostedCompile.Resolve.Acquired j.seed j.input j.world j.root files (requestState s) u es imp root ∧
      HostedProof.Reset reset ∧
      thread j.seed e.host j.fuel j.input j.world [] start b (site+31) sender (es ++ [reset]) ∧
      Reads {j with files := files} e.host start b (site+31) sender (es ++ [reset]) ∧
      NormalizerCall j.seed f imp root site sender target entered ∧
      ∀ fuel,
        let eval := invoke j.seed fuel 16 (Normalize.input imp root)
        let bounded := ∃ k c, k ≤ fuel ∧ Steps j.seed e.host.env target entered returnIP c k
        ((∃ r, eval = some r) ↔ bounded) ∧ (eval = none ↔ ¬ bounded) ∧
        ∀ k out, (∃ r, eval = some r ∧ r.count = k ∧ Same (view r.window r.final).mem out) ↔
          k ≤ fuel ∧ ∃ c, Steps j.seed e.host.env target entered returnIP c k ∧
            Same (view f.window c).mem out := by
  have chain := h.chain
  revert chain
  repeat (apply Exists.imp; intro)
  repeat apply And.imp_right
  intro call
  exact ⟨call,fun fuel => ⟨call.invoke_iff fuel,call.none_iff fuel,call.invoke_exact fuel⟩⟩

end FormLang.Stage2.LinuxStart
