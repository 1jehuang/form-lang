import FormLang.Architecture.ServiceResidentDone

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- Observing READY in the fixed 64-bit projection suffices to recover the
installed header. The auxiliary zero-limit run needs no controller history. -/
theorem started {ram cpu plan x ie st d s n} (boot : Startup.Run ram cpu plan x)
    (obs : Enroll.launch x ie st d n = some (.header s)) (pc : s.pc = 0x11e428) :
    ∃ h, Enroll.Started ram x st d h s := by
  have same : ∀ {m t}, Enroll.Timeline x ie st d m t → t = .header s := by
    intro m t path
    have eq := (path.exact n).mp ⟨_,obs,pc⟩
    subst m
    exact Option.some.inj (path.actual.symm.trans obs)
  let inputs : Controller.Inputs := fun _ =>
    ⟨⟨fun _ => 0,0,0,0,0,0,0,0,fun _ => 0,0,0,0⟩,fun _ => 0,fun _ => .quiet⟩
  obtain ⟨j,xs,tag,r⟩ := ServiceResident.Raw.run boot.armed inputs st d 0 (by decide)
  have set := Prime.setup boot
  rcases Enroll.linked boot set r (Nonce.linked boot set r) with
    ⟨_,_,bad⟩ | ⟨h,v,_,a,_⟩
  · obtain ⟨w,eq,_⟩ := bad.wipe
    rw [same (bad.clock ie)] at eq
    cases eq
  · obtain rfl := Enroll.State.header.inj (same (a.clock ie))
    exact ⟨h,a⟩

#print axioms started

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
