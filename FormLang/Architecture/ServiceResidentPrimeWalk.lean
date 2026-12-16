import FormLang.Architecture.ServiceResidentPrimePreserve
import FormLang.Architecture.ServiceResidentStartup
import FormLang.Architecture.ServiceResidentTerminal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime

/-- Both the CALL slot and ring stores lie inside the terminal frame's write set. -/
theorem pages {ram x m} (a : Startup.Armed ram x) (k : Keeps x.m.mem m) :
    ServiceResidentPages.Ready resident (image m) := by
  apply ServiceResidentWipe.ready_frame (Controller.source_ready a.source)
  intro b outside
  have away : ¬Allowed (b - b % 8) := by
    unfold ServiceResidentWipe.Written ServiceResidentWipe.Scanned at outside
    unfold Allowed Scheduler.GP
    omega
  unfold image
  rw [k _ away]
  rfl

/-- A fresh walk in either tenant, independent of any cached translation. -/
theorem mapped {ram x m} (a : Startup.Armed ram x) (k : Keeps x.m.mem m)
    (t : Sys.KBootPages.Tenant) (v : Nat) (inside : v < 0x200000 ∨ Scheduler.GP v) :
    ∃ L : X86.Leaf, (ServiceResidentPages.walk resident (image m) t v).1 = some L ∧
      L.w ∧ L.u = false ∧ L.frame + v % 4096 = v := by
  rw [(pages a k).kernel t v (by unfold Scheduler.GP at inside; omega)]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  change v / 4096 * 4096 + v % 4096 = v
  omega

#print axioms pages
#print axioms mapped

end FormLang.Architecture.ServiceResidentWitnessElf.Prime
