import FormLang.Architecture.ServiceResidentGateSpec

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

/-- A projected probe returns to the live gate and clears the selected flag. -/
theorem returned {x w : XSt} {m c} (text : Text x.m.mem) (sp : x.r RSP = 0x11af90)
    (a : Scheduler.Pick x w m c) :
    ∃ u r, Sys.KReady.X64.Native (Scheduler.enter .probe x) r u c.cost (22+16*c.probes) ∧
      r.m.mem (r.r RSP) = 0x11e550 ∧
      let z := exec1 .ret r
      Scheduler.Guard z ∧ Scheduler.owner z = c.owner ∧ w = Scheduler.takeFlag z ∧
      Text z.m.mem ∧ Mapped z ∧ Trail 17 (entry z) ⟨0x11e5ad,w⟩ := by
  obtain ⟨z,ret,g,o,rfl⟩ := a.call
  obtain ⟨u,r,native,ra,rfl⟩ := ret.path
  have t := text.frame ret.frame
  have mapped : Mapped (exec1 .ret r) := by
    have gp := (Scheduler.entered .probe sp).gp
    refine ⟨native.stable.hit (gp (addr CUR) (by unfold Scheduler.GP; decide) false), ?_⟩
    intro p lo hi wr
    apply native.stable.hit
    apply gp
    unfold Scheduler.GP addr Sys.KReady.X64.base
    omega
  exact ⟨u,r,native,ra,g,o,rfl,t,mapped,passed t mapped g⟩

#print axioms returned

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
