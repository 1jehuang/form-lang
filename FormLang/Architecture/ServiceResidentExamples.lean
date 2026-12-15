import FormLang.Architecture.ServiceResident
import FormLang.Architecture.ServiceResidentCallsWitness

namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentCalls (work reply fixed)
open ServicePilotRecurring (counter)
open Sys.KReady.Progress (Round)
open Sys.KServiceLedger (tickets)

/-- All four response tags in one controller projection. Owner 2's cancellation
advances its bank epoch without adding a third native invocation. -/
theorem mixed (ram : BootByteWalk.Bytes) (initial : XSt) (p : ServicePilotProbeBoot.Plan)
    (f : Controller.Inputs) :
    ∃ src dst h a b es u x rs y k, oracle src = some dst ∧
      Startup.Run ram initial p x ∧
      Execution ram x f src dst h [a,b] es u rs y k ∧
      es.map (fun e => (e.frame.owner,e.response)) =
        [(0,.rejected),(1,.invalid),(2,.cancelled),(0,.result 41),(1,.rejected)] ∧
      es.filterMap reply = [.invalid,.result 41] ∧
      (es.filterMap work).map (fun q => (q.owner,q.code.length)) = [(1,1),(0,0)] ∧
      es.map Entry.charge = [0,1,0,0,0] ∧ es.length = 5 ∧
      counter y = 2 ∧ y.m.mem 0x11b400 = 5 ∧ (rs.flatMap Round.calls).length = 7 ∧
      (Admission.account Admission.bankLayout y 2).epoch =
        (Admission.account Admission.bankLayout (Controller.start x h) 2).epoch + 1 := by
  -- Reuse only the wire witness. All physical conclusions refer to execute's y.
  obtain ⟨src,dst,h,a,b,es,u,_,_,ok,wire,_,entries,answers,jobs,charges,_⟩ :=
    ServiceResidentWitnessElf.mixed_calls ram initial (fun i => fixed (f i).scratch (f i).gf i)
  obtain ⟨x,rs,y,k,boot,run⟩ := execute wire ram initial p f
  have len : es.length = 5 := by simpa using congrArg List.length entries
  have calls : (es.filterMap work).length = 2 := by simpa using congrArg List.length jobs
  refine ⟨src,dst,h,a,b,es,u,x,rs,y,k,ok,boot,run,entries,answers,jobs,charges,len,
    run.invoked.trans calls,run.numbered.trans len,by rw [run.indexed,len]; rfl,?_⟩
  have cancelled : ((owned 2 es).map fun e => tickets e.response).sum = 1 := by
    have t := congrArg (fun xs => ((xs.filter (fun p => 2 == p.1)).map
      (fun p => tickets p.2)).sum) entries
    rw [List.filter_map, List.map_map] at t
    exact t
  exact (run.balances (i := 2) (by decide)).2.trans (congrArg (_ + ·) cancelled)

#print axioms mixed
end FormLang.Architecture.ServiceResident
