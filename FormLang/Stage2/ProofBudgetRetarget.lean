import FormLang.Stage2.ProofBudgetCalibration

/-!
# Reuse a returning proof execution at another sufficient budget

The budget bounds each nested guest, not the caller or total execution.
Neither audit is a positive verdict. The thread retains its actual replies,
including reset and output effects, and the original LinuxExec assumptions.
-/
namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open HostPort (Window Event)
open LinuxExec (State)
open HostedProof (St Ordered Executed ParseCall CheckCall Projection Clean)
open ProofDriver (RAM Ports Trace Invocation Input run parsed precheck checked attempt_iff)
open ProofDriver.Budget

variable {seed : Bytes} {w : Window} {h : RAM} {x y : State} {fuel other : Nat}
  {p : ProofJobs.Module} {s : St} {es : List Event} {tr : Trace}

/-- No checker reply is needed for a job rejected by its parser or frame test. -/
private theorem ordered_of_replies {io next : Ports} {a : Nat} {js : List ProofJobs.Job}
    (ord : Ordered h io a js es)
    (agree : ∀ j ∈ js, parsed h next j = parsed h io j ∧
      ProofDriver.frame h next j = ProofDriver.frame h io j ∧
      precheck h next j = precheck h io j ∧
      (precheck h io j = 0 → checked h next j = checked h io j)) :
    Ordered h next a js es := by
  induction ord with
  | nil => exact .nil
  | reject valid bad reset parse =>
    obtain ⟨ps,_,status,_⟩ := agree _ (.head _)
    exact .reject valid (by rwa [status]) reset
      (by simpa only [ParseCall,ps] using parse)
  | decline valid pre bad reset parse stage check =>
    obtain ⟨ps,restaged,status,cs⟩ := agree _ (.head _)
    have same := cs pre
    refine .decline valid (status.trans pre) ?_ reset ?_ stage ?_
    · simpa only [ne_eq,attempt_iff,status,same] using bad
    · simpa only [ParseCall,ps] using parse
    · simpa only [CheckCall,restaged,same] using check
  | cons valid good reset parse stage check reports _ ih =>
    obtain ⟨ps,restaged,status,cs⟩ := agree _ (.head _)
    have same := cs (attempt_iff.mp good).1
    refine .cons valid ?_ reset ?_ stage ?_ reports (ih fun j hit => agree j (.tail _ hit))
    · simpa only [attempt_iff,status,same] using good
    · simpa only [ParseCall,ps] using parse
    · simpa only [CheckCall,restaged,same] using check

/-- Receipts read only the parser replies for jobs actually visited, not
an extension of the service to every hypothetical input. -/
private theorem marks_of_replies {io next : Ports} {js : List ProofJobs.Job}
    (agree : ∀ j ∈ js, parsed h next j = parsed h io j) (m : RAM) :
    js.foldl (HostedProof.Guards.mark h next) m = js.foldl (HostedProof.Guards.mark h io) m := by
  induction js generalizing m with
  | nil => rfl
  | cons j js ih =>
    have step : HostedProof.Guards.mark h next m j = HostedProof.Guards.mark h io m j := by
      simp only [HostedProof.Guards.mark,agree j (.head _)]
    rw [List.foldl_cons,List.foldl_cons,step]
    exact ih (fun k hit => agree k (.tail _ hit)) _

private theorem retarget_executed (done : Executed h (ports seed fuel) s es)
    (ok : LinuxSeed.verify seed = true) (input : Input h p) (tests : audit seed fuel h = true)
    (limit : peak seed fuel h ≤ other) : Executed h (ports seed other) s es := by
  have same := (stable_exact ok input tests limit).2
  have agree : ∀ j ∈ (run h (ports seed fuel)).seen,
      parsed h (ports seed other) j = parsed h (ports seed fuel) j := by
    intro j seen
    rw [parsed,parsed,ports,ports,invoke_stable ok tests limit (parser_mem seen)]
  refine ⟨done.same,by rw [same]; exact done.checked,by rw [same]; exact done.status,?_,?words⟩
  case words =>
    rw [same,marks_of_replies agree]
    exact done.receipts
  rw [same]
  apply ordered_of_replies done.ordered
  intro j seen
  have ps := agree j seen
  have restaged : ProofDriver.frame h (ports seed other) j = ProofDriver.frame h (ports seed fuel) j := by
    rw [ProofDriver.frame,ProofDriver.frame,ps]
  refine ⟨ps,restaged,by simp only [precheck,ps,restaged],fun pre => ?_⟩
  rw [checked,checked,restaged,ports,ports,invoke_stable ok tests limit (checker_mem ⟨seen,pre⟩)]

/-- Each occurrence keeps its own physical execution, even if several events
are equal. The new canonical return is used only to bound its count. -/
private theorem retarget_thread {history full : List Event} {pc dst : Nat}
    (path : Thread seed w fuel history pc x dst y es) (ok : LinuxSeed.verify seed = true)
    (pass : audit seed other h = true) (slots : reachedSlots seed other h = reachedSlots seed fuel h)
    (ord : Ordered h (ports seed fuel) (h 12000) (run h (ports seed fuel)).seen full)
    (sub : es ⊆ full) : Thread seed w other history pc x dst y es := by
  induction path with
  | silent steps => exact .silent steps
  | cons steps act body _ ih =>
    refine .cons steps act ?_ (ih (by intro ev hit; exact sub (.tail _ hit)))
    cases body with
    | reset cmd watch ran => exact .reset cmd watch ran
    | print cmd ran => exact .print cmd ran
    | invoke guest ran _ clean =>
      obtain ⟨_,slot,_,_,obs⟩ := slot_of_event ord (sub (.head _)) guest
      have hit := mem_reachedSlots.mpr slot
      rw [← slots] at hit
      obtain ⟨_,eval,_⟩ := clear_iff.mp (slot_clear pass hit)
      refine .invoke guest ran ?_ clean
      rw [invoke_count ok guest ran.nested ran.fresh obs.input eval]
      exact ((invoke_iff ok).mp eval).count

/-- Change only the per-guest budget and the choice of projection. The
same initial CPU, final CPU, caller state and events witness both runs. -/
theorem Direct.retarget (direct : Direct seed w fuel x h s es tr y)
    (ok : LinuxSeed.verify seed = true) (input : Input h p) (tests : audit seed fuel h = true)
    (pass : audit seed other h = true) : ∃ tr2, Direct seed w other x h s es tr2 y := by
  have limit := (audit_exact ok input tests).mp pass
  have done := retarget_executed direct.observed.done ok input tests limit
  obtain ⟨start,addr,path,_⟩ := direct.implemented
  have next := retarget_thread path ok pass (reachedSlots_stable ok input tests limit)
    direct.observed.done.ordered (List.Subset.refl _)
  let fallback : Invocation := ⟨w.toWindow,x,0,0,x⟩
  obtain ⟨t,pr⟩ := done.project fallback (physical_calls next)
  have clean : Projection seed h (ports seed other) es t (Clean seed) :=
    pr.weaken fun _ _ valid => valid.1
  exact ⟨t,⟨⟨direct.observed.path,done⟩,direct.observed.responses,direct.observed.issued,
    clean,clean.monitored done⟩,⟨start,addr,next,pr⟩,direct.result⟩

end FormLang.Stage2.ProofGate.Port
