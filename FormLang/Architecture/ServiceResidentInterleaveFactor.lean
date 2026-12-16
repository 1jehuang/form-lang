import FormLang.Architecture.ServiceResidentInterleaveSchedule
import FormLang.Architecture.ServiceResidentInterleaveWake
import FormLang.Architecture.ServiceResidentInterleaveLatch
import FormLang.Architecture.ServiceResidentInterleaveObserve
import FormLang.Architecture.ServiceResidentInterleaveWriteback
import FormLang.Architecture.ServiceResidentInterleaveErase

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

variable {ram cpu plan x ie st d f q u rs v}

/-- Applies even to an unoffered wake and to both cleanup outcomes.
No exterior address need equal its original value. -/
theorem compatible (boot : Startup.Run ram cpu plan x) (ie : Bool) (st d : Status)
    (f : Mask.Supply) : Compatible x ie st d f := by
  intro v a m
  cases a with
  | @before n v p =>
    simp only [install,stepAt,Enroll.Fabric.tick boot (Enroll.Fabric.reached boot p)]
    cases Enroll.stepAt x ie st d v <;> simp only [Option.map_none,Option.map_some,arrive_install]
  | @active _ _ _ n t a p _ _ =>
    have h := action (covered a p) st d f m (fun park => wake_install park m f)
    simp only [install,stepAt,h]
    cases tick st d f t <;> simp only [Option.map_none,Option.map_some,hand_install]
  | @scrub s w keep part =>
    have eq := clearing part m
    simp only [install,stepAt,eq,Option.map_map]
    rfl

/-- At any prefix, changing the timing of external actions does not
change the CPU projection or any reply if event order is preserved. -/
theorem factor (boot : Startup.Run ram cpu plan x) (ie : Bool) (st d : Status)
    (f : Mask.Supply) (q : List Pulse) : execute x ie st d f q =
      (launch x ie st d f (ticks q)).map (merge (Nonce.Shared.traffic x q)) :=
  Compatible.factor (compatible boot ie st d f) boot q

theorem cut (boot : Startup.Run ram cpu plan x) (r : execute x ie st d f q = some (u,rs)) :
    ∃ v, Cut ram x ie st d f q u rs v := by
  rw [Bus.factor boot] at r
  obtain ⟨v,path,eq⟩ := Option.map_eq_some_iff.mp r
  have a := view boot path
  have ready := Prime.pages boot.armed (Prime.Keeps.refl _)
  have z := Nonce.Shared.commute (memory v) ready (events q)
  have same : blend (memory v) (Prime.image x.m.mem) = memory v := by
    funext addr
    unfold blend
    split
    · rfl
    · next away => exact (a.fixed addr (mt safe_write away)).symm
  rw [same] at z
  cases eq
  exact ⟨v,path,a,rfl,by rw [memory_install boot a.path]; exact z⟩

#print axioms compatible
#print axioms factor
#print axioms cut

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
