import Lean
import FormLang.Backend.X64TsoProgress

namespace FormLang.Backend.X64.TsoControl.Regression
open Isa Sys.Tso

private def zero : Nat → Nat := fun _ => 0
private def published := upd zero 0 1
private def poll : Cpu := ⟨.poll,0,zero,[],false⟩
private def loaded : Cpu := {poll with pc := poll.pc+1, regs := upd poll.regs 0 (readB poll.buf zero (poll.regs 1) % W64)}
private def tested : Cpu := {loaded with pc := loaded.pc+1, zf := (X64.exec1 (.test 0) (flags loaded.regs loaded.zf)).zf}
private def writer : Cpu := ⟨.writer,0,upd zero 0 1,[],false⟩
private def stored : Cpu := {writer with pc := writer.pc+1, buf := writer.buf ++ [(writer.regs 1,writer.regs 0 % W64)]}
private def flushed : Cpu := {stored with buf := []}
private def back : Cpu := {tested with pc := 0}

private theorem first {u v w m n} (act : Local u m v n) :
    Step ⟨[u,w],m⟩ ⟨[v,w],n⟩ := ⟨0,by simp,v,n,act,rfl⟩
private theorem second {u v w m n} (act : Local u m v n) :
    Step ⟨[w,u],m⟩ ⟨[w,v],n⟩ := ⟨1,by simp,v,n,act,rfl⟩

/-- The competitor publishes after TEST but before JZ. JZ must use the saved
zero flag, even though a fresh memory read would see one. -/
theorem competitor_between_test_and_branch :
    Prefix.Trace Step ⟨[poll,writer],zero⟩
      [⟨[poll,writer],zero⟩, ⟨[loaded,writer],zero⟩,
       ⟨[tested,writer],zero⟩, ⟨[tested,stored],zero⟩,
       ⟨[tested,flushed],published⟩, ⟨[back,flushed],published⟩] := by
  have flush : Local stored zero flushed published := by
    change Local ⟨.writer,1,upd zero 0 1,[(0,1)],false⟩ zero
      ⟨.writer,1,upd zero 0 1,[],false⟩ (upd zero 0 1)
    exact .flush
  apply Prefix.Trace.next (first (.issue (.load rfl)))
  apply Prefix.Trace.next (first (.issue (.test rfl)))
  apply Prefix.Trace.next (second (.issue (.store rfl)))
  apply Prefix.Trace.next (second flush)
  apply Prefix.Trace.next (first (.issue (.branch (o := -2) rfl rfl)))
  exact .stop _

example : published 0 = 1 ∧ back.pc = 0 ∧ back.regs 0 = 0 := by decide

/-- Nonzero saved data selects the exit PC, using an actual JZ retirement. -/
example : Retire ⟨.poll,2,upd zero 0 1,[],false⟩ published
    ⟨.poll,3,upd zero 0 1,[],false⟩ := .branch (o := -2) rfl rfl

/-- Native JMP is independently retired, and the writer can loop forever. -/
example : Retire ⟨.writer,1,upd zero 0 1,[],false⟩ published writer :=
  .jump (o := -1) rfl rfl

/-- The pending JZ relation is retained across arbitrary memory publication. -/
example : Match ⟨sourceImage .poll,1,tested.regs,[]⟩ tested := by
  exact .pollBranch

private def source : Control.Machine :=
  ⟨[⟨sourceImage .poll,0,zero,[]⟩,⟨sourceImage .writer,0,upd zero 0 1,[]⟩],zero⟩

private theorem initial_inv : Control.Inv source := by
  constructor
  · intro a; exact Nat.zero_le _
  · intro t ht
    simp [source] at ht
    rcases ht with rfl | rfl
    all_goals
      refine ⟨?_,?_,?_⟩
      · intro o ho
        simp [sourceImage] at ho
        rcases ho with rfl
        trivial
      · intro a
        simp [zero,upd] <;> split <;> omega
      · intro w hw; simp at hw

private theorem initial_related : Related source ⟨[poll,writer],zero⟩ := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi hx
  have h : i = 0 ∨ i = 1 := by simp at hx; omega
  rcases h with rfl | rfl
  · exact .pollLoad
  · exact .writerStore

/-- Safety is derived from the source Boolean invariant, not assumed as a
simulation or as a bound on the number of times around either back edge. -/
example : ∃ cs, Prefix.Trace SampleStep source cs ∧
    Prefix.Aligned Related cs
      [⟨[poll,writer],zero⟩, ⟨[loaded,writer],zero⟩,
       ⟨[tested,writer],zero⟩, ⟨[tested,stored],zero⟩,
       ⟨[tested,flushed],published⟩, ⟨[back,flushed],published⟩] :=
  trace_sim competitor_between_test_and_branch initial_related (boolean_safe initial_inv)

namespace Witness
open Progress

-- Publish immediately after LD read zero. Exactly five additional poll
-- retirements are required: stale TEST/JZ, then successful LD/TEST/JZ.
private def one : Cpu := ⟨.poll,1,upd back.regs 0 1,[],true⟩
private def checkOne : Cpu := {one with pc := 2, zf := false}
private def exited : Cpu := {checkOne with pc := 3}
private def schedule : Nat → Event
  | 1 => .write
  | 2 => .flush
  | _ => .poll

private def sample : Nat → Pair
  | 0 => ⟨poll,writer,zero⟩
  | 1 => ⟨loaded,writer,zero⟩
  | 2 => ⟨loaded,stored,zero⟩
  | 3 => ⟨loaded,flushed,published⟩
  | 4 => ⟨tested,flushed,published⟩
  | 5 => ⟨back,flushed,published⟩
  | 6 => ⟨one,flushed,published⟩
  | 7 => ⟨checkOne,flushed,published⟩
  | _ => ⟨exited,flushed,published⟩

private theorem steps : ∀ n, Tick (schedule n) (sample n) (sample (n+1))
  | 0 => .poll (.load rfl)
  | 1 => .write (.store rfl)
  | 2 => .flush
  | 3 => .poll (.test rfl)
  | 4 => .poll (.branch (o := -2) rfl rfl)
  | 5 => .poll (.load rfl)
  | 6 => .poll (.test rfl)
  | 7 => .poll (.branch (o := -2) rfl rfl)
  | _+8 => .poll (.jump (o := 0) rfl rfl)

private theorem fair : Fair sample schedule := by
  refine ⟨steps,⟨1,rfl⟩,?_,fun n => ⟨n+3,by omega,rfl⟩⟩
  intro n pending
  have clear : ∀ k, (sample (k+3)).writer.buf = [] := fun
    | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
  by_cases le : n ≤ 2
  · exact ⟨2,le,rfl⟩
  · exact False.elim (pending (by simpa [Nat.sub_add_cancel (show 3 ≤ n by omega)] using clear (n-3)))

private theorem permanent : ∀ j ≥ 3, (sample j).mem 0 = 1 := by
  have after : ∀ k, (sample (k+3)).mem 0 = 1 := fun
    | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
  intro j hj
  simpa [Nat.sub_add_cancel hj] using after (j-3)

theorem sharp : Fair sample schedule ∧ polls schedule 3 4 = 4 ∧
    (sample 7).reader.pc ≠ 3 ∧ (sample 8).reader.pc = 3 ∧ (∀ j ≥ 3, (sample j).mem 0 = 1) ∧
    ∃ n, ∀ j ≥ n, (sample j).mem 0 = 1 ∧ (sample j).reader.pc = 3 ∧
      (sample j).reader.regs 0 ≠ 0 :=
  ⟨fair,rfl,by decide,rfl,permanent,Progress.progress fair (.load rfl)
    (.store rfl rfl (by simp)) rfl⟩

end Witness

open Lean in
run_meta do
  for n in #[``Progress.Tick.native, ``Progress.progress, ``Progress.five_polls, ``Witness.sharp] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M4: {n}: {axs}"

#print axioms local_sim
#print axioms step_sim
#print axioms trace_sim
#print axioms boolean_safe
end FormLang.Backend.X64.TsoControl.Regression
