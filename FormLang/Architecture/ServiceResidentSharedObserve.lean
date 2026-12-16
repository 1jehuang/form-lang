import FormLang.Architecture.ServiceResidentSharedCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open ServiceResidentBus (events)
open ServiceResidentDma (requests reserved)
open Hardware.ServiceDma (AgreeOutside)

variable {ram x ie st d q u rs v} (c : Cut ram x ie st d q u rs v)
include c

/-- Observe the actual mixed execution, retaining walk updates in shared RAM. -/
theorem Cut.observe :
    ServiceResidentPages.Ready resident u.memory ∧
    (∀ a, ServiceResidentWipe.Written a → u.memory a = v.memory a) ∧
    ServiceResidentDma.Separated (u.memory, rs)
      ((ServiceResidentDma.walks (events q)).foldl (ServiceResidentPages.advance resident) v.memory)
      (Hardware.ServiceDma.run (requests (events q)) ram) := by
  have h := c.frame.observe (events q)
  rw [c.exact] at h
  exact h

/-- Equal ordered requests preserve exterior agreement and yield equal replies. -/
theorem Cut.separate {ram2 x2 ie2 st2 d2 q2 u2 rs2 v2}
    (g : Cut ram2 x2 ie2 st2 d2 q2 u2 rs2 v2)
    (same : AgreeOutside reserved ram ram2)
    (order : requests (events q) = requests (events q2)) :
    AgreeOutside reserved u.memory u2.memory ∧ rs = rs2 := by
  have h := c.frame.separate g.frame same order
  rw [c.exact, g.exact] at h
  exact h

/-- A fresh walk in either tenant uses the actual output memory. -/
theorem Cut.mapped (t : Sys.KBootPages.Tenant) (a : Nat) (inside : a < 0x200000 ∨ Scheduler.GP a) :
    ∃ l : X86.Leaf, (ServiceResidentPages.walk resident u.memory t a).1 = some l ∧
      l.w ∧ l.u = false ∧ l.frame + a % 4096 = a := by
  have h := c.frame.mapped (events q) t a inside
  rw [c.exact] at h
  exact h

#print axioms Cut.observe
#print axioms Cut.separate
#print axioms Cut.mapped
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
