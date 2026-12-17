import FormLang.Stage2.ModuleGuestDecision
import FormLang.Stage2.HostedCompileModuleFailure
import FormLang.Stage2.ProofBudgetRun

/-!
# One measured return at the exact module threshold

Unlike an arbitrary proof job, a resolved slot-16 input always has a
returning path. Select that path before the budget. Below its count there
is no bounded return; at and above the count the entire invocation agrees.
No bound on the enclosing compiler, OS latency or wall time follows.
-/
namespace FormLang.Stage2
open Artifact (Bytes)
open LinuxExec (view)
open ProofDriver (Invocation RAM)
open ProofDriver.Budget (invoke start)
open ProofJobs (Cells)

namespace ProofDriver.Budget

/-- An existing measured return fixes every other budget on this input.
Choose the greater of the two limits to exploit determinism of invoke. -/
theorem Return.exact {seed : Bytes} {limit cmd : Nat} {m : RAM} {r : Invocation}
    (ret : Return seed limit cmd m r) (ok : LinuxSeed.verify seed = true) (other : Nat) :
    invoke seed other cmd m = if r.count ≤ other then some r else none := by
  split
  · exact (invoke_iff ok).mpr {ret with count := by assumption}
  rename_i short
  cases eval : invoke seed other cmd m with
  | none => rfl
  | some v =>
    have actual := (invoke_iff ok).mp eval
    have left : invoke seed (max limit other) cmd m = some r :=
      (invoke_iff ok).mpr {ret with count := Nat.le_trans ret.count (Nat.le_max_left ..)}
    have right : invoke seed (max limit other) cmd m = some v :=
      (invoke_iff ok).mpr {actual with count := Nat.le_trans actual.count (Nat.le_max_right ..)}
    cases Option.some.inj (left.symm.trans right)
    exact False.elim (short actual.count)

end ProofDriver.Budget

namespace HostedCompile.Normalize
open ProofGate (Files)
open ProofImports (Resolved)
open LinuxExec.Staging (window)

variable {seed : Bytes} {files : Files} {imp root : Cells} {r : Invocation} {limit : Nat}

structure Measured (seed : Bytes) (files : Files) (imp root : Cells) (r : Invocation) : Prop where
  resolved : Resolved true files imp root
  positive : 0 < r.count
  total : ∀ limit, ProofDriver.Budget.invoke seed limit 16 (input imp root) =
    if r.count ≤ limit then some r else none
  split : ModuleGuest.NativeSplit seed r.window files r.initial r.final

theorem total (ok : LinuxSeed.verify seed = true) (res : Resolved true files imp root) :
    ∃ r, Measured seed files imp root r := by
  obtain ⟨y,done⟩ := ModuleGuest.verified_split ok (ProofDriver.Budget.entry _) res (resolvedInput res).2
  obtain ⟨_,call,_⟩ := done.fetched
  obtain ⟨a,k,_,_,addr,_,_,run,_⟩ := call.execution
  let v : Invocation := ⟨window,start (input imp root),a,k+1,y⟩
  have ret : ProofDriver.Budget.Return seed (k+1) 16 (input imp root) v :=
    ⟨rfl,rfl,addr,Nat.le_refl _,run⟩
  exact ⟨v,res,Nat.succ_pos _,ret.exact ok,done⟩

namespace Measured
variable (h : Measured seed files imp root r)
include h

theorem at_count : ProofDriver.Budget.invoke seed r.count 16 (input imp root) = some r := by
  rw [h.total,ite_eq_left (Nat.le_refl _)]

theorem eq {q : Invocation} (ran : ProofDriver.Budget.invoke seed limit 16 (input imp root) = some q) :
    r = q ∧ r.count ≤ limit := by
  rw [h.total] at ran
  split at ran <;> first | contradiction | exact ⟨Option.some.inj ran,by assumption⟩

theorem exact_stop (bad : ProofGate.plan true files = none) :
    let code := (view r.window r.final).mem 524286
    1 ≤ code ∧ code ≤ 5 ∧ (view r.window r.final).mem 524287 = 0 ∧
      Jobs.diagnostic code = 27 + code := by
  obtain ⟨lo,hi,zero⟩ := h.split.error (h.split.refuse.mp bad)
  refine ⟨lo,hi,zero,?_⟩
  simp only [Jobs.diagnostic]
  split <;> omega

end Measured
end HostedCompile.Normalize
end FormLang.Stage2
