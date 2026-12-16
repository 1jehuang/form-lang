import FormLang.Architecture.ServiceResidentDoneReply
import FormLang.Architecture.ServiceResidentMask

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open ServiceResident.Grant

/-- The all-CPU schedule recovers the original projected header machine. -/
theorem uniform {ram x h s st d inputs j bs tr u n lo hi}
    (a : Enroll.Started ram x st d h s)
    (same : ∀ ie q, ServiceResidentBus.ticks q = Enroll.price s.reads h →
      let z := Nonce.Shared.traffic x q
      let r := Enroll.Fabric.overlay z.1 s
      Enroll.Fabric.execute x ie st d q = some (.header r,z.2) ∧
        Mask.Checked ram x inputs st d j h bs tr u n r lo hi) :
    Mask.Checked ram x inputs st d j h bs tr u n s lo hi := by
  have ticks (k : Nat) : ServiceResidentBus.ticks (List.replicate k .cpu) = k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, ServiceResidentBus.ticks, ih]
  obtain ⟨run, checked⟩ := same false _ (ticks (Enroll.price s.reads h))
  rw [plain (a.clock false).actual] at run
  have eq := Enroll.State.header.inj (Prod.mk.inj (Option.some.inj run)).1
  exact eq.symm ▸ checked

#print axioms uniform

end FormLang.Architecture.ServiceResidentWitnessElf.Done
