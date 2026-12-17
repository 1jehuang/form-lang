import FormLang.Stage2.ProofBudgetWalk

/-!
# An audit failure is not a rejected proof

A rejected proof can have a perfectly clean run. Conversely a missing
return or arithmetic exception prevents this audit from establishing the
verdict. Once a budget succeeds, a larger one changes neither the sequence
of reached jobs nor any status word, even when a proof is rejected.
-/
namespace FormLang.Stage2.ProofDriver.Budget
open Artifact (Bytes)
open LinuxSeed (guestWords guestBase address imageBase)
open LinuxExec (State Entry Steps view returnIP arena bank)
open LinuxExec.Staging (window initial stack phys ps)

open ProofJobs (Job Module)
variable {bs : Bytes} {fuel left n ip cmd : Nat} {x y : State} {m : RAM} {r : Invocation}
variable {h : RAM} {j : Job} {more : Nat}

def Tested (bs : Bytes) (fuel : Nat) (h : RAM) (j : Job) : Prop :=
  clear bs fuel (parser j.kind) (parserInput h j) = true ∧
  (precheck h (ports bs fuel) j = 0 →
    clear bs fuel (parser j.kind+1) (restore h (frame h (ports bs fuel) j)) = true)

theorem audit_iff : audit bs fuel h = true ↔
    ∀ j ∈ (run h (ports bs fuel)).seen, Tested bs fuel h j := by
  simp only [audit,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,Tested]
  refine forall_congr' fun j => forall_congr' fun _ => and_congr_right' ?_
  by_cases pre : precheck h (ports bs fuel) j = 0 <;> simp [pre]

/-- Precisely a missing bounded return, or a returning machine whose
slot-specific arithmetic test failed. Neither clause tests guest status. -/
def Problem (bs : Bytes) (fuel cmd : Nat) (m : RAM) :=
  (¬ ∃ r, Return bs fuel cmd m r) ∨
  ∃ r, Return bs fuel cmd m r ∧ HostedProof.clear bs cmd r = false

theorem problem_iff (ok : LinuxSeed.verify bs = true) :
    Problem bs fuel cmd m ↔ clear bs fuel cmd m = false := by
  simp only [Problem,← invoke_iff ok,clear]
  cases invoke bs fuel cmd m <;> simp

def Incomplete (bs : Bytes) (fuel : Nat) (h : RAM) : Prop :=
  ∃ j ∈ (run h (ports bs fuel)).seen,
    Problem bs fuel (parser j.kind) (parserInput h j) ∨
    precheck h (ports bs fuel) j = 0 ∧
      Problem bs fuel (parser j.kind+1) (restore h (frame h (ports bs fuel) j))

theorem incomplete_iff (ok : LinuxSeed.verify bs = true) :
    Incomplete bs fuel h ↔ audit bs fuel h = false := by
  simp only [audit,List.all_eq_false,Bool.not_eq_true,Bool.and_eq_false_iff,Bool.or_eq_false_iff,bne_eq_false_iff_eq,
    Incomplete,problem_iff ok]

private theorem increase (ok : LinuxSeed.verify bs = true) (limit : fuel ≤ more)
    (checked : clear bs fuel cmd m = true) (j : Job) :
    ports bs more j cmd m = ports bs fuel j cmd m ∧ clear bs more cmd m = true := by
  obtain ⟨r,old,test⟩ := clear_iff.mp checked
  have ret := (invoke_iff ok).mp old
  have next := (invoke_iff ok).mpr (show Return bs more cmd m r from
    {ret with count := Nat.le_trans ret.count limit})
  exact ⟨by rw [ports,ports,next,old],clear_iff.mpr ⟨r,next,test⟩⟩

theorem Tested.increase (a : Tested bs fuel h j) (ok : LinuxSeed.verify bs = true)
    (limit : fuel ≤ more) :
    attempt h (ports bs more) j = attempt h (ports bs fuel) j ∧ Tested bs more h j := by
  obtain ⟨parsedEq,clearP⟩ := Budget.increase ok limit a.1 j
  change parsed h (ports bs more) j = parsed h (ports bs fuel) j at parsedEq
  have frameEq : frame h (ports bs more) j = frame h (ports bs fuel) j := by
    rw [frame,frame,parsedEq]
  have status : precheck h (ports bs more) j = precheck h (ports bs fuel) j := by
    simp only [precheck,parsedEq,frameEq]
  by_cases pre : precheck h (ports bs fuel) j = 0
  · obtain ⟨checkedEq,clearC⟩ := Budget.increase ok limit (a.2 pre) j
    have same : checked h (ports bs more) j = checked h (ports bs fuel) j := by
      rw [checked,checked,frameEq,checkedEq]
    exact ⟨by simp only [attempt,status,parsedEq,same],clearP,fun _ => frameEq.symm ▸ clearC⟩
  exact ⟨by simp only [attempt,status,parsedEq,ne_eq,pre,not_false_eq_true,↓reduceIte],
    clearP,fun bad => (pre (status.symm.trans bad)).elim⟩

private theorem same_process {f g : Job → Option Fault} (total : Nat) (jobs : List Job)
    (agree : ∀ j ∈ (process f total jobs).seen, g j = f j) :
    process g total jobs = process f total jobs := by
  induction jobs generalizing total with
  | nil => rfl
  | cons j js ih =>
    rw [process] at agree
    rw [process,process]
    cases eq : f j with
    | some v => simp only [eq] at agree; rw [agree j (.head _),eq]
    | none =>
      simp only [eq,Result.cons] at agree
      rw [agree j (.head _),eq]
      exact congrArg (·.cons j) (ih _ (fun k mem => agree k (.tail _ mem)))

theorem stable {p : Module} (ok : LinuxSeed.verify bs = true) (input : Input h p)
    (tests : audit bs fuel h = true) (limit : fuel ≤ more) :
    audit bs more h = true ∧ run h (ports bs more) = run h (ports bs fuel) := by
  have every := audit_iff.mp tests
  have same : run h (ports bs more) = run h (ports bs fuel) := by
    rw [input.agree] at every
    rw [input.agree,input.agree]
    exact same_process _ _ fun j mem => ((every j mem).increase ok limit).1
  rw [audit_iff,same]
  exact ⟨fun j mem => ((every j mem).increase ok limit).2,rfl⟩

end FormLang.Stage2.ProofDriver.Budget
