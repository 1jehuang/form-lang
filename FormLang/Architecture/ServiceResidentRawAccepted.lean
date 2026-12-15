import FormLang.Architecture.ServiceResidentRawObserver
import FormLang.Architecture.ServiceResidentPoll

/-! Successful stop in the projected transfer trace, including the final drain. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

theorem stopped_iff {ram x f status d limit j xs} (armed : Startup.Armed ram x) :
    Receipt ram x f status d limit j xs .stopped ↔
      ∃ h bs, Header.Valid h ∧ Offers h 0 bs ∧ bs.length < limit ∧
        xs = Traffic.schedule h bs ∧ Follows d 0 xs ∧ Traffic.Walk status 0 xs j true xs := by
  constructor
  · rintro ⟨rx, result⟩
    cases result with
    | @stopped h bs _ more done =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,run,_⟩ := done.endState
      obtain ⟨valid, offers⟩ := offers_iff.mpr ⟨_,_,_,_,run.wire⟩
      exact ⟨h,bs,valid,offers,more,rfl,rx,done.walk⟩
  · rintro ⟨h,bs,valid,offers,more,rfl,rx,walk⟩
    have outcome := ResidentPoll.classify armed valid offers f status
    exact ⟨rx,.stopped more (outcome.success_iff.mp walk).2⟩

private theorem replay (input : Bytes) :
    input = window (fun k => input[k]?.getD 0) 0 input.length := by
  apply List.ext_getElem
  · rw [window_length]
  · intro i hi _
    simp [window, List.getElem?_eq_getElem hi]

theorem immediate {ram x h bs limit} (armed : Startup.Armed ram x) (valid : Header.Valid h)
    (offers : Offers h 0 bs) (more : bs.length < limit) (f : Controller.Inputs) :
    ∃ status d j, Receipt ram x f status d limit j (Traffic.schedule h bs) .stopped := by
  obtain ⟨input,output,_,_,wire⟩ := offers_iff.mp ⟨valid,offers⟩
  let rx := Traffic.stream false (Traffic.schedule h bs)
  refine ⟨fun _ => 0x21, fun k => rx[k]?.getD 0, input.length + output.length, ?_⟩
  exact (stopped_iff armed).mpr ⟨h,bs,valid,offers,more,rfl,replay rx,Traffic.immediate wire⟩

#print axioms stopped_iff
#print axioms immediate
end FormLang.Architecture.ServiceResident.Raw
