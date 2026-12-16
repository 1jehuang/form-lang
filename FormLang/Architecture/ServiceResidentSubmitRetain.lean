import FormLang.Architecture.ServiceResidentSubmitLoaded
import FormLang.Architecture.ServiceResidentSubmitOverlay
import FormLang.Architecture.ServiceResidentInterleavePrepared

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open Enroll.Fabric (overlay)

theorem Trail.overlay_run {st d n s t} (a : Trail st d n s t) (m : BootByteWalk.Bytes) :
    Submit.run st d n (overlay m s) = some (overlay m t) := by
  induction n generalizing s with
  | zero => exact congrArg (fun u => some (overlay m u)) (show s = t from a)
  | succ n ih =>
    obtain ⟨access,u,stepEq,rest⟩ := a
    rw [Submit.run, step_overlay access, stepEq]
    exact ih rest

#print axioms Trail.overlay_run

theorem Text.overlay {s : S} (t : Text s.base.m.mem) (m : BootByteWalk.Bytes) :
    Text (Enroll.Fabric.overlay m s).base.m.mem := by
  apply t.move
  intro a lo hi
  apply Nonce.Shared.fill_safe m s.base.m.mem a
  constructor
  · unfold ServiceResidentDma.reserved; omega
  · intro k
    cases k <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

#print axioms Text.overlay

theorem Loaded.overlay {ram x h b st d s j y v} (a : Loaded ram x h b st d s j y v)
    {m : BootByteWalk.Bytes} {y' v' : S}
    (other : Loaded ram x h b st d (Enroll.Fabric.overlay m s) j y' v') :
    y' = Enroll.Fabric.overlay m y ∧ v' = Enroll.Fabric.overlay m v := by
  exact ⟨Option.some.inj (other.front.run.symm.trans (a.front.overlay_run m)),
    Option.some.inj (other.path.path.run.symm.trans (a.path.path.overlay_run m))⟩

#print axioms Loaded.overlay

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
