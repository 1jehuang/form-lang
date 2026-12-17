import FormLang.Stage2.ProofBudgetPhysical
import FormLang.Stage2.ProofBudgetExact

/-!
# The exact instruction limit on the reached physical guest calls

Only the original walk is known to have passed its arithmetic and return
audit. Every other budget is characterized against that walk's physical
invocations. This compares per-guest counts, not total work, cycles or
system call latency. No acceptance premise is used.
-/
namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open HostPort (Window Event)
open LinuxExec (State)
open ProofDriver (RAM Trace Input run output)
open ProofDriver.Budget

variable {seed : Bytes} {w : Window} {h : RAM} {x y : State} {fuel other : Nat}
  {p : ProofJobs.Module} {s : HostedProof.St} {es : List Event} {tr : Trace}

/-- Occurrences lie between the same two physical CPUs as the audited
proof driver. The central guest in Physical has no imposed count bound. -/
structure Calibration (seed : Bytes) (w : Window) (fuel : Nat) (x : State) (h : RAM)
    (es : List Event) (y : State) : Prop where
  observed : ∀ n, n ∈ reachedCounts seed fuel h ↔
    ∃ ev r, Physical seed w fuel x y es ev r ∧ r.count = n
  maximum : ((run h (ports seed fuel)).seen = [] ∧ peak seed fuel h = 0) ∨
    ∃ ev r, Physical seed w fuel x y es ev r ∧ r.count = peak seed fuel h
  exact : ∀ n, audit seed n h = true ↔ ∀ ev r, Physical seed w fuel x y es ev r → r.count ≤ n
  stable : ∀ n, audit seed n h = true →
    run h (ports seed n) = run h (ports seed fuel) ∧
    reachedSlots seed n h = reachedSlots seed fuel h ∧ reachedCounts seed n h = reachedCounts seed fuel h

namespace Direct
variable (direct : Direct seed w fuel x h s es tr y) (ok : LinuxSeed.verify seed = true)
  (tests : audit seed fuel h = true)
include direct ok tests

theorem count_iff {n : Nat} : n ∈ reachedCounts seed fuel h ↔
    ∃ ev r, Physical seed w fuel x y es ev r ∧ r.count = n := by
  rw [mem_reachedCounts]
  constructor
  · rintro ⟨cmd,m,b,hit,eval,rfl⟩
    obtain ⟨ev,r,_,call,_,_,same,count⟩ := direct.slot_call ok tests (mem_reachedSlots.mp hit)
    cases Option.some.inj (eval.symm.trans same)
    exact ⟨ev,r,call,count⟩
  rintro ⟨ev,r,call,rfl⟩
  obtain ⟨m,b,slot,_,eval,count⟩ := direct.call_slot ok tests call
  exact ⟨_,m,b,mem_reachedSlots.mpr slot,eval,count.symm⟩

theorem maximum : ((run h (ports seed fuel)).seen = [] ∧ peak seed fuel h = 0) ∨
    ∃ ev r, Physical seed w fuel x y es ev r ∧ r.count = peak seed fuel h := by
  by_cases empty : (run h (ports seed fuel)).seen = []
  · exact .inl ⟨empty,peak_empty empty⟩
  obtain ⟨cmd,m,r,hit,ret,_,count⟩ := peak_attained ok tests empty
  exact .inr ((direct.count_iff ok tests).mp
    (mem_reachedCounts.mpr ⟨cmd,m,r,hit,(invoke_iff ok).mpr ret,count⟩))

theorem calibration (input : Input h p) : Calibration seed w fuel x h es y := by
  have top := direct.maximum ok tests
  refine ⟨fun _ => direct.count_iff ok tests,top,?_,?_⟩
  · intro n
    rw [audit_exact ok input tests]
    constructor
    · intro limit ev r call
      obtain ⟨_,_,slot,_,eval,count⟩ := direct.call_slot ok tests call
      rw [count]
      exact Nat.le_trans (count_le_peak (mem_reachedSlots.mpr slot) eval) limit
    intro every
    rcases top with ⟨_,zero⟩ | ⟨ev,r,call,count⟩
    · rw [zero]; exact Nat.zero_le _
    rw [← count]; exact every ev r call
  intro n passed
  have enough := (audit_exact ok input tests).mp passed
  exact ⟨(stable_exact ok input tests enough).2,reachedSlots_stable ok input tests enough,
    reachedCounts_stable ok input tests enough⟩

end Direct

/-- Failure at a new limit, given a prior complete audit, really has an
over-budget invocation in the *original* process. It need not be an
invocation reached by a run with the smaller limit. -/
theorem Calibration.insufficient (c : Calibration seed w fuel x h es y)
    (ok : LinuxSeed.verify seed = true) :
    Incomplete seed other h ↔ ∃ ev r, Physical seed w fuel x y es ev r ∧ other < r.count := by
  rw [incomplete_iff ok,← Bool.not_eq_true,c.exact]
  constructor
  · intro bad
    apply Classical.byContradiction
    exact fun no => bad fun ev r hit => Nat.le_of_not_gt (fun gt => no ⟨ev,r,hit,gt⟩)
  rintro ⟨ev,r,hit,gt⟩ all
  exact Nat.not_le.mpr gt (all ev r hit)

theorem Calibration.verdict (c : Calibration seed w fuel x h es y)
    (pass : audit seed other h = true) :
    ProofDriver.verdict h (ports seed other) = ProofDriver.verdict h (ports seed fuel) := by
  rw [ProofDriver.verdict,ProofDriver.verdict,output,output,(c.stable _ pass).1]

end FormLang.Stage2.ProofGate.Port
