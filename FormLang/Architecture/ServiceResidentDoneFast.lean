import FormLang.Architecture.ServiceResidentDoneFinal
import FormLang.Architecture.ServiceResidentEnrollLatency
import FormLang.Architecture.ServiceResidentEnrollImmediate

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- A zero-turn receipt recovers the opening walk at the same header cut. -/
private theorem readyReads {ram cpu plan x h s d} (boot : Startup.Run ram cpu plan x)
    (a : Enroll.Started ram x (fun _ => 0x21) d h s) :
    s.reads = 30 + 16*h.accounts.length := by
  let inputs : Controller.Inputs := fun _ =>
    ⟨⟨fun _ => 0,0,0,0,0,0,0,0,fun _ => 0,0,0,0⟩,fun _ => 0,fun _ => .quiet⟩
  obtain ⟨j,xs,tag,r⟩ := ServiceResident.Raw.run boot.armed inputs (fun _ => 0x21) d 0 (by decide)
  have set := Prime.setup boot
  rcases Enroll.linked boot set r (Nonce.linked boot set r) with
    ⟨_,_,bad⟩ | ⟨g,v,rest,b,_,_,walk⟩
  · exact (bad.not_started a).elim
  obtain ⟨rfl,rfl⟩ := a.unique b
  obtain ⟨hello,nonce⟩ := Nonce.now h.nonce
  exact (walk.unique ((hello.append nonce).append (Enroll.immediate a.valid))).1

/-- First-ready zero-mask CALL in the fixed 64-bit resident projection. -/
theorem fastest {ram cpu plan x h s d} (boot : Startup.Run ram cpu plan x)
    (a : Enroll.Started ram x (fun _ => 0x21) d h s) (stop : Mask.pair d s = 0)
    (f : Mask.Supply) (ie : Bool) :
    ∃ t, Reply x (fun _ => 0x21) d f s 217 (s.reads+14) true (Traffic.send (done 0)) t ∧
      Finished x ie (fun _ => 0x21) d f (22701 + 234*h.accounts.length) (.scrub t (last t true)) := by
  obtain ⟨t,r⟩ := (prepared boot a).immediate stop f
  refine ⟨t,r,?_⟩
  have finish := r.toEnd.finished a ie
  rw [a.latency.2.2.mpr (readyReads boot a),
    show 1960 + 234*h.accounts.length + (217 + ServiceResidentWipe.Scrub.cost true) =
      22701 + 234*h.accounts.length by unfold ServiceResidentWipe.Scrub.cost; simp; omega] at finish
  exact finish

#print axioms fastest

end FormLang.Architecture.ServiceResidentWitnessElf.Done
