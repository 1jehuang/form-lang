import FormLang.Architecture.ServiceResidentCommon
import FormLang.Architecture.ServicePilotNormal

/-! Agreement up to the guest RET, independent of delivery memory and caller return. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Same
open Backend.X64 Sys.KBootPages
open ServicePilotNormal (Started Execution guest)
open ServicePilotWitnessElf (pilot)
open ServicePilotRetirement (Endpoint pilot_checks)

private theorem root_eq : jobCR3 resident .a = jobCR3 pilot .a := by
  have r := ServicePilotOnly.pages resident_checks.image
  have p := ServicePilotOnly.pages pilot_checks.image
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at r p
  exact (r.2 .a (by simp)).trans (p.2 .a (by simp)).symm

theorem restore {q c scratch u v} (e : Started resident q c scratch u)
    (p : Started pilot q c scratch v) : u = v := by
  have a := e.restore
  have b := p.restore
  rw [BootRestore.execute, ServicePilotOnly.restore resident_checks.image] at a
  rw [BootRestore.execute, ServicePilotOnly.restore pilot_checks.image] at b
  exact Option.some.inj (a.symm.trans b)

theorem entry (c u) : guest resident c u = guest pilot c u := by
  have loaded (k) : ServicePilotIretLink.loaded resident k = ServicePilotIretLink.loaded pilot k := by
    unfold ServicePilotIretLink.loaded
    rw [root_eq]
  let x := ServicePilotFrame.build (ServicePilotCallerFrame.before c) (ServicePilotEnter.request c)
  let z := Guest.Shim.resume x u
  exact congrArg (fun k => { z with m := { ServicePilotReadyDerive.entered k 1 with
    reg := fun r => if r < 16 then z.r r else 0 } })
    (loaded (ServicePilotFrameMachine.supervisor x.m.mem))

theorem agreement {q c scratch mem mem' gf u v z t out other n m}
    (e : Execution resident q c scratch mem gf u z out n)
    (p : Execution pilot q c scratch mem' gf v t other m) :
    u = v ∧ guest resident c u = guest pilot c v ∧ z = t ∧ n = m := by
  have h := restore e.start p.start
  subst v
  have path := e.run.path
  rw [entry] at path
  exact ⟨rfl, entry c u, ret_det Guest.Low.Wrapper.terminal path p.run.path⟩

theorem ready {s t} (h : BootCacheWalk.Ready pilot t s) : BootCacheWalk.Ready resident t s := by
  have r := ServicePilotOnly.pages resident_checks.image
  have p := h.live.certified
  refine ⟨⟨r, ?_, h.live.activeRoot⟩, h.psc, h.tlb, h.user⟩
  simp only [accept, Bool.and_eq_true] at r p
  intro tenant l hl i hi
  rw [checked r.1 tenant l hl i hi, ← checked p.1 tenant l hl i hi]
  exact h.live.tables tenant l hl i hi

theorem endpoint {q g z} (h : Endpoint pilot q g z) : Endpoint resident q g z := by
  refine ⟨?_, ready h.ready, h.stack, h.cr3, h.root, h.peer, h.controller, h.answer, h.canonical⟩
  have a := h.int
  rw [ServicePilotGuestDecode.interrupt, (ServicePilotCode.user pilot_checks.code).1] at a
  rw [ServicePilotGuestDecode.interrupt, (ServicePilotCode.user resident_checks.code).1]
  exact a

#print axioms agreement
#print axioms endpoint
end FormLang.Architecture.ServiceResidentWitnessElf.Same
