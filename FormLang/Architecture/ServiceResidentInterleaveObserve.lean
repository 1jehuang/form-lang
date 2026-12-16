import FormLang.Architecture.ServiceResidentInterleaveView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)
open ServiceResidentDma (requests reserved)
open Hardware.ServiceDma (AgreeOutside)

variable {ram x ie st d f q u rs v} (c : Cut ram x ie st d f q u rs v)
include c

/-- Observe the actual mixed execution, retaining walk updates in shared RAM. -/
theorem Cut.observe :
    ServiceResidentPages.Ready resident (memory u) ∧
    (∀ a, ServiceResidentWipe.Written a → (memory u) a = (memory v) a) ∧
    ServiceResidentDma.Separated ((memory u), rs)
      ((ServiceResidentDma.walks (events q)).foldl (ServiceResidentPages.advance resident) (memory v))
      (Hardware.ServiceDma.run (requests (events q)) ram) := by
  have h := ServiceResidentDma.history c.frame.ready (events q)
  have sep := ServiceResidentDma.factor (events q) c.frame.ready (fun _ _ => rfl) c.frame.outer
  rw [c.exact] at h sep
  refine ⟨h.1, ?_, sep⟩
  intro a wrote
  have ok := safe_write wrote
  exact h.2 a ok.1 ok.2

/-- Equal ordered requests preserve exterior agreement and yield equal replies. -/
theorem Cut.separate {ram2 x2 ie2 st2 d2 f2 q2 u2 rs2 v2}
    (g : Cut ram2 x2 ie2 st2 d2 f2 q2 u2 rs2 v2)
    (same : AgreeOutside reserved ram ram2)
    (order : requests (events q) = requests (events q2)) :
    AgreeOutside reserved (memory u) (memory u2) ∧ rs = rs2 := by
  have h := ServiceResidentDma.replies c.frame.ready g.frame.ready (by
    intro a off
    exact (c.frame.outer a off).trans ((same a off).trans (g.frame.outer a off).symm)) order
  rw [c.exact, g.exact] at h
  exact h

/-- A fresh walk in either tenant uses the actual output memory. -/
theorem Cut.mapped (t : Sys.KBootPages.Tenant) (a : Nat) (inside : a < 0x200000 ∨ Scheduler.GP a) :
    ∃ l : X86.Leaf, (ServiceResidentPages.walk resident (memory u) t a).1 = some l ∧
      l.w ∧ l.u = false ∧ l.frame + a % 4096 = a := by
  rw [c.observe.1.kernel t a (by unfold Scheduler.GP at inside; omega)]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  change a / 4096 * 4096 + a % 4096 = a
  omega

#print axioms Cut.observe
#print axioms Cut.separate
#print axioms Cut.mapped
end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
