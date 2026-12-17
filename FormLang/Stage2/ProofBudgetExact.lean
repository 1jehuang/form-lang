import FormLang.Stage2.ProofBudgetExactCounts

/-!
# Exact instruction bound for an audited proof walk

Given one successful audit, replay the same invocations even at a smaller
budget, provided each reached guest can finish. The unchanged returns
preserve the arithmetic checks and the driver's entire result, including
any rejection. This is not a termination or acceptance claim for arbitrary
seeds or inputs.
-/
namespace FormLang.Stage2.ProofDriver.Budget
open Artifact (Bytes)
open ProofJobs (Job Module)

variable {bs : Bytes} {fuel other cmd : Nat} {h m : RAM} {p : Module} {j : Job}

/-- Only reached calls need to be replayed. The final state and exact
instruction count are preserved, not merely the guest status word. -/
theorem invoke_stable (ok : LinuxSeed.verify bs = true) (tests : audit bs fuel h = true)
    (limit : peak bs fuel h ≤ other) (hit : (cmd,m) ∈ reachedSlots bs fuel h) :
    invoke bs other cmd m = invoke bs fuel cmd m := by
  obtain ⟨r,ran,_⟩ := clear_iff.mp (slot_clear tests hit)
  have ret := (invoke_iff ok).mp ran
  rw [ran,invoke_iff ok]
  exact {ret with count := Nat.le_trans (count_le_peak hit ran) limit}

private theorem same_frame (ok : LinuxSeed.verify bs = true) (tests : audit bs fuel h = true)
    (limit : peak bs fuel h ≤ other) (seen : j ∈ (run h (ports bs fuel)).seen) :
    precheck h (ports bs other) j = precheck h (ports bs fuel) j ∧
    frame h (ports bs other) j = frame h (ports bs fuel) j := by
  have same : parsed h (ports bs other) j = parsed h (ports bs fuel) j := by
    rw [parsed,parsed,ports,ports,invoke_stable ok tests limit (parser_mem seen)]
  have restaged : frame h (ports bs other) j = frame h (ports bs fuel) j := by
    rw [frame,frame,same]
  exact ⟨by simp only [precheck,same,restaged],restaged⟩

private theorem retest (ok : LinuxSeed.verify bs = true) (tests : audit bs fuel h = true)
    (limit : peak bs fuel h ≤ other) (seen : j ∈ (run h (ports bs fuel)).seen) :
    Tested bs other h j := by
  have both := audit_iff.mp tests j seen
  constructor
  · rw [clear,invoke_stable ok tests limit (parser_mem seen)]
    exact both.1
  intro pre
  obtain ⟨status,restaged⟩ := same_frame ok tests limit seen
  rw [status] at pre
  rw [restaged,clear,invoke_stable ok tests limit (checker_mem ⟨seen,pre⟩)]
  exact both.2 pre

/-- Agreement on the reached prefix suffices, even on a first fault. -/
private theorem same_run {io next : Ports} (input : Input h p)
    (agree : ∀ j ∈ (run h io).seen, attempt h next j = attempt h io j) :
    run h next = run h io := by
  rcases input.outcome io with ⟨same,all⟩ | ⟨front,j,back,f,pos,first,failed,same⟩
  · rw [same] at agree ⊢
    rw [input.agree,processed (fun k hit => (agree k hit).trans (all k hit)),input.jobs.1,Nat.zero_add]
  rw [same] at agree ⊢
  exact input.fail_stop pos
    (fun k hit => (agree k (List.mem_append_left _ hit)).trans (first k hit))
    ((agree j (List.mem_append_right _ (.head _))).trans failed)

/-- Replay at every sufficient bound, including the measured peak itself. -/
theorem stable_exact (ok : LinuxSeed.verify bs = true) (input : Input h p)
    (tests : audit bs fuel h = true) (limit : peak bs fuel h ≤ other) :
    audit bs other h = true ∧ run h (ports bs other) = run h (ports bs fuel) := by
  rcases Nat.le_total fuel other with larger | smaller
  · exact stable ok input tests larger
  have same : run h (ports bs other) = run h (ports bs fuel) :=
    same_run input fun _ seen => ((retest ok tests limit seen).increase ok smaller).1.symm
  rw [audit_iff,same]
  exact ⟨fun _ seen => retest ok tests limit seen,rfl⟩

theorem reachedSlots_stable (ok : LinuxSeed.verify bs = true) (input : Input h p)
    (tests : audit bs fuel h = true) (limit : peak bs fuel h ≤ other) :
    reachedSlots bs other h = reachedSlots bs fuel h := by
  simp only [reachedSlots,(stable_exact ok input tests limit).2,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j seen
  obtain ⟨status,restaged⟩ := same_frame ok tests limit seen
  rw [status,restaged]

theorem reachedCounts_stable (ok : LinuxSeed.verify bs = true) (input : Input h p)
    (tests : audit bs fuel h = true) (limit : peak bs fuel h ≤ other) :
    reachedCounts bs other h = reachedCounts bs fuel h := by
  rw [reachedCounts,reachedCounts,reachedSlots_stable ok input tests limit]
  have same : (reachedSlots bs fuel h).map (fun s => invoke bs other s.1 s.2) =
      (reachedSlots bs fuel h).map (fun s => invoke bs fuel s.1 s.2) :=
    List.map_congr_left fun _ hit => invoke_stable ok tests limit hit
  simpa only [List.filterMap_map,Function.comp_def] using
    congrArg (List.filterMap fun v : Option Invocation => v.map (·.count)) same

/-- Different successful calibrations cannot yield different thresholds. -/
theorem peak_eq (ok : LinuxSeed.verify bs = true) (input : Input h p)
    (tests : audit bs fuel h = true) (passed : audit bs other h = true) :
    peak bs other h = peak bs fuel h := by
  rcases Nat.le_total fuel other with larger | smaller
  · rw [peak,peak,reachedCounts_stable ok input tests (Nat.le_trans (peak_le ok) larger)]
  rw [peak,peak,reachedCounts_stable ok input passed (Nat.le_trans (peak_le ok) smaller)]

/-- Exact per-invocation fuel threshold for the return and arithmetic audit,
not a threshold for a positive proof verdict. -/
theorem audit_exact (ok : LinuxSeed.verify bs = true) (input : Input h p)
    (tests : audit bs fuel h = true) : audit bs other h = true ↔ peak bs fuel h ≤ other := by
  constructor
  · intro passed
    rw [← peak_eq ok input tests passed]
    exact peak_le ok
  exact fun limit => (stable_exact ok input tests limit).1

theorem incomplete_exact (ok : LinuxSeed.verify bs = true) (input : Input h p)
    (tests : audit bs fuel h = true) : Incomplete bs other h ↔ other < peak bs fuel h := by
  rw [incomplete_iff ok,← Bool.not_eq_true,audit_exact ok input tests,Nat.not_le]

end FormLang.Stage2.ProofDriver.Budget
