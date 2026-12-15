import FormLang.Architecture.ServicePilotFaultWindow
import FormLang.Architecture.ServicePilotFaultRet
import FormLang.Architecture.ServicePilotFaultIsolation

/-! All ten paid calls of one charged history. A guarded fetch can instead
be refused at each pending RET, before or after either dispatch. These are
thirty alternative cuts, not thirty failures during one execution. -/
namespace FormLang.Architecture.ServicePilotFaultExample
open Backend.X64 (XSt)
open ServicePilotProbeBoot (Plan)
open ServicePilotBootWindow (inputsOf offered port)
open ServicePilotMailExamples (allSix allSix_calls embedded_calls)
open ServicePilotTickMaximum (full dispatches)
open ServicePilotHistory (Schedule)
open ServicePilotFaultWindow (Selected)
open ServicePilotFaultBoundary (Boundary)
open ServicePilotFaultLive (Refusal)
open ServicePilotLoadedRun (load)
open ServicePilotWitnessElf (pilot)
open ServicePilotPrefixTimer (view)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open ServicePilotTickFailTail (run)

private theorem ten : (inputsOf (offered allSix)).length = 10 := by
  have six : (ServicePilotMailbox.calls port (offered allSix)).length = 6 := allSix_calls
  rw [inputsOf,List.length_append,embedded_calls,six]

/-- No preselected history, admitted calls, cache hits, slot contents,
extra guard register or console readiness hypotheses. -/
theorem thirty (ram : BootByteWalk.Bytes) (x : XSt) (p : Plan) (f : Schedule) :
    ∃ b mid y n, ServicePilotProbeBoot.Run ram x p f (full f) (offered allSix) b mid y n 20 ∧
      counter y = 10 ∧ ∀ i < 10, ∃ as q bs prev after prior m,
        inputsOf (offered allSix) = as ++ q :: bs ∧ as.length = i ∧
        Selected ram p f (full f) b y n 20 as q bs prev after prior (2*i) ∧
        ∀ credit ∈ [3,2,1], ∀ err, ∃ v a z,
          Boundary ram q v credit 0x2001a1 a m ∧
          Refusal a (ServicePilotDeliveredAD.fetchX a 0x202000)
            (view (load pilot ram) v a 0x202000) credit err (f i).gf z ∧
          prior + (m+1) + 11283*(3+i) + 21*(2*i+2+2) + 4 + p.timer.jumps ≤
            221265 + p.timer.jumps ∧
          ∀ s j, (run z s j).status = 17 ∧ (run z s j).reads ≤ 15000000 ∧
            ∀ t addr, Sys.KBootPages.privateByte t addr → bytes (run z s j).out addr = 0 := by
  obtain ⟨b,mid,y,n,d,r⟩ := ServicePilotProbeBoot.execute ram x p f (full f) (offered allSix)
  have actual := dispatches r.body.history
  rw [ten] at actual
  subst d
  have count := r.body.count
  have six : (ServicePilotMailbox.calls port (offered allSix)).length = 6 := allSix_calls
  rw [six] at count
  refine ⟨b,mid,y,n,r,count,?_⟩
  intro i hi
  let qs := inputsOf (offered allSix)
  have h : i < qs.length := ten.symm ▸ hi
  have split : qs = qs.take i ++ qs[i] :: qs.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
  have len : (qs.take i).length = i := by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt h)]
  obtain ⟨prev,after,prior,ticks,selected⟩ := ServicePilotFaultWindow.at_call r split
  have used := dispatches selected.left
  rw [len] at used
  subst ticks
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,m,_,_,_,cuts⟩ :=
    selected.split
  refine ⟨_,_,_,prev,after,prior,m,split,len,selected,?_⟩
  intro credit hc err
  obtain ⟨v,a,z,boundary,refused⟩ := ServicePilotFaultRet.at_ret cuts err (f i).gf credit hc
  have work := selected.cost m boundary.work
  rw [len] at work
  refine ⟨v,a,z,boundary,refused,work,?_⟩
  intro s j
  have tail := refused.refused.fail s j
  exact ⟨tail.status,tail.bounded,(ServicePilotFaultIsolation.scrub refused s j).1⟩

#print axioms thirty
end FormLang.Architecture.ServicePilotFaultExample
